//! Компиляция функции целиком: параметры (атрибуты `noalias`/`nonnull`/`readonly`),
//! тело, возврат с проверкой постусловий и сборка текста определения.

use crate::prelude::*;

impl Compiler {
    /// Привязывает параметр функции к переменной; ссылки получают `noalias nonnull dereferenceable [readonly]`.
    pub fn bind_param(&mut self, pname: &str, t: &Ty, mutable: bool, params: &mut Vec<tir::Param>, pos: Pos) -> R<()> {
        let pn = Opd::Param(pname.to_string());
        let mk = |ty: LTy, attrs: tir::ParamAttrs| tir::Param { ty, name: Opd::Param(pname.to_string()), attrs };
        match t {
            Ty::Int(l, h) => {
                let w = fit(*l, *h);
                params.push(mk(LTy::I(w), Default::default()));
                let v = V::int(pn.clone(), (*l, *h), w);
                if mutable {
                    let a = self.alloca(t);
                    self.store(LTy::I(w), pn.clone(), &a);
                    self.add_var(&pname, Kind::Mem(a), t.clone(), true, Some((*l, *h)));
                } else {
                    self.add_var(&pname, Kind::Ssa(V { sg: *l < 0, ..v }), t.clone(), false, Some((*l, *h)));
                }
            }
            Ty::Bool | Ty::F64 => {
                let l = self.lty(t);
                params.push(mk(l.clone(), Default::default()));
                if mutable {
                    let a = self.alloca(t);
                    self.store(l, pn.clone(), &a);
                    self.add_var(&pname, Kind::Mem(a), t.clone(), true, None);
                } else {
                    self.add_var(&pname, Kind::Ssa(V::plain(pn.clone(), t.clone())), t.clone(), false, None);
                }
            }
            Ty::Unit => {
                params.push(mk(LTy::Unit, Default::default()));
                self.add_var(&pname, Kind::Ssa(V::unit()), Ty::Unit, false, None);
            }
            Ty::Ref(inner, m) if matches!(**inner, Ty::Slice(_)) => {
                let el = if let Ty::Slice(e) = &**inner { (**e).clone() } else { unreachable!() };
                let (_, a) = self.size_align(&el);
                params.push(mk(LTy::Ptr, tir::ParamAttrs { noalias: true, nonnull: true, align: Some(a.max(1)), readonly: !*m, ..Default::default() }));
                let len = Opd::Param(format!("{}.len", pname));
                params.push(tir::Param { ty: LTy::I(64), name: len.clone(), attrs: Default::default() });
                self.add_var(&pname, Kind::Alias(Opd::Fat(Box::new(pn.clone()), Box::new(len)), *m), (**inner).clone(), *m, None);
            }
            Ty::Ref(inner, m) => {
                let (s, a) = self.size_align(inner);
                params.push(mk(LTy::Ptr, tir::ParamAttrs { noalias: true, nonnull: true, align: Some(a.max(1)), deref: Some(s), readonly: !*m, ..Default::default() }));
                self.add_var(&pname, Kind::Alias(pn.clone(), *m), (**inner).clone(), *m, None);
            }
            Ty::Array(..) | Ty::Adt(..) | Ty::Vec(..) => {
                let (s, a) = self.size_align(t);
                params.push(mk(LTy::Ptr, tir::ParamAttrs { noalias: true, nonnull: true, align: Some(a.max(1)), deref: Some(s), ..Default::default() }));
                let id = self.add_var(&pname, Kind::Mem(pn.clone()), t.clone(), mutable, None);
                if let Ty::Vec(_) = t {
                    self.register_vec(id);
                }
            }
            _ => return err(pos, "invalid parameter type"),
        }
        Ok(())
    }

    /// Компилирует один экземпляр функции: параметры, предусловия, тело, проверка постусловий.
    pub(crate) fn compile_fn(&mut self, inst: Inst) -> R<()> {
        let def = inst.def.clone();
        self.f = FnState::new();
        self.f.bind = inst.bind.clone();
        self.f.fast = def.attrs.iter().any(|a| a == "fast");
        self.f.is_main = def.name == "main";
        let (ptys, ret) = self.fn_sig(&def, &inst.bind)?;
        self.f.ret = ret.clone();
        let mut params = vec![];
        // statics видны только в main
        if self.f.is_main {
            for sd in self.statics.clone() {
                let t = self.resolve(&sd.ty, &HashMap::new(), false)?;
                if !self.zero_ok(&t) {
                    return Err(format!("error: static `{}` is zero-initialised, but its type does not contain 0", sd.name));
                }
                let (s, a) = self.size_align(&t);
                let _ = s;
                let l = self.lty(&t);
                let gname = format!("static.{}", sd.name);
                let exists = self.module.globals.iter().any(|g| matches!(g, tir::Global::Static { name, .. } if *name == gname));
                if !exists {
                    self.module.globals.push(tir::Global::Static { name: gname.clone(), ty: l, align: a.max(1) });
                }
                let range = t.range();
                self.add_var(&sd.name, Kind::Mem(Opd::Global(gname)), t, true, range);
            }
        }
        if ret.is_agg() {
            let (_, a) = self.size_align(&ret);
            params.push(tir::Param { ty: LTy::Ptr, name: Opd::Named("sret".into()), attrs: tir::ParamAttrs { noalias: true, sret: Some(self.lty(&ret)), align: Some(a), ..Default::default() } });
            self.f.sret = Some(Opd::Named("sret".into()));
        }
        self.push_scope();
        for (p, t) in def.params.iter().zip(ptys.iter()) {
            self.bind_param(&p.name, t, p.mutable, &mut params, def.pos)?;
        }
        self.f.fn_name = def.name.replace('.', "::");
        self.assume_pre(&def)?;
        let body_v = self.block(&def.body, Some(&ret))?;
        if body_v.ty != Ty::Never {
            let rpos = def.body.tail.as_ref().map(|t| t.pos).unwrap_or(def.pos);
            self.emit_return(body_v, rpos)?;
        }
        self.pop_scope();
        // сборка
        let rt = match &ret {
            Ty::Unit => LTy::Void,
            t if t.is_agg() => LTy::Void,
            t => self.lty(t),
        };
        self.finish_fn(rt, &inst.ll, params);
        Ok(())
    }

    /// Закрывает функцию: забирает накопленные блоки и allocas из FnState и кладёт `tir::Func` в модуль.
    pub fn finish_fn(&mut self, rt: LTy, ll: &str, params: Vec<tir::Param>) {
        let mut blocks = std::mem::take(&mut self.f.blocks);
        for b in &mut blocks {
            if b.term.is_none() {
                b.term = Some(Term::Unreachable);
            }
        }
        let allocas = std::mem::take(&mut self.f.allocas);
        self.module.funcs.push(tir::Func { name: ll.to_string(), ret: rt, params, allocas, blocks });
    }

    /// Возврат значения: приведение к типу результата, проверка постусловий, освобождение `Vec`, `ret`.
    pub fn emit_return(&mut self, v: V, pos: Pos) -> R<()> {
        let ret = self.f.ret.clone();
        let v = self.coerce(v, &ret, "return value", pos)?;
        if !self.f.posts.is_empty() {
            self.check_posts(&v, pos)?;
        }
        match &ret {
            Ty::Unit => {
                self.drop_scopes(0);
                self.term(Term::Ret(None))
            }
            t if t.is_agg() => {
                let sret = self.f.sret.clone().unwrap();
                self.memcpy(&sret, &v.op, t, true);
                self.drop_scopes(0);
                self.term(Term::Ret(None));
            }
            t => {
                let l = self.lty(t);
                let o = self.opnd(&v);
                self.drop_scopes(0);
                self.term(Term::Ret(Some((l, o))));
            }
        }
        Ok(())
    }
}
