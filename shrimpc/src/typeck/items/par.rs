//! `par for`: вынос тела цикла в отдельную функцию, упаковка окружения и вызов
//! рантайма `__shrimp_par_for`. Анализ на гонки — в `sema::parcheck`.

use crate::prelude::*;

/// Захваченная переменная: тип параметра и значения для упаковки в окружение.
pub struct Cap {
    pub name: String,
    pub ty: Ty,
    /// значения полей окружения (для среза: указатель и длина)
    pub vals: Vec<(LTy, Opd)>, // (тип, операнд)
}

impl Compiler {
    /// `par for`: проверяет отсутствие гонок, выносит тело в функцию, упаковывает окружение и вызывает рантайм.
    pub fn par_for(&mut self, var: &str, lo: &Expr, hi: &Expr, body: &Block, pos: Pos) -> R<V> {
        let lv = self.expr(lo, None)?;
        let hv = self.expr(hi, None)?;
        let (rl, rh) = match (lv.ty.range(), hv.ty.range()) {
            (Some(a), Some(b)) => (a, b),
            _ => return err(pos, "`par for` range bounds must be integers"),
        };
        if !subset(rl, I64.range().unwrap()) || !subset(rh, I64.range().unwrap()) {
            return err(pos, "`par for` bounds must fit into i64");
        }
        let mut outer: HashSet<String> = HashSet::new();
        for sc in &self.f.scopes {
            outer.extend(sc.keys().cloned());
        }
        let info = analyze(body, var, &outer, pos)?;

        // --- захват переменных
        let mut caps: Vec<Cap> = vec![];
        for n in &info.used {
            let id = match self.lookup(n) {
                Some(i) => i,
                None => continue,
            };
            let vr = self.f.vars[id].clone();
            match &vr.ty {
                Ty::Int(..) | Ty::Bool | Ty::F64 => {
                    let v = self.expr(&Expr { k: EK::Path(vec![n.clone()]), pos }, None)?;
                    let (lt, op, ty) = match &v.ty {
                        Ty::Int(l, h) => {
                            let w = fit(*l, *h);
                            (LTy::I(w), self.int_conv(&v, w), Ty::Int(*l, *h))
                        }
                        Ty::Bool => (LTy::I(1), v.op.clone(), Ty::Bool),
                        _ => (LTy::F64, self.opnd(&v), Ty::F64),
                    };
                    caps.push(Cap { name: n.clone(), ty, vals: vec![(lt, op)] });
                }
                Ty::Unit | Ty::Never | Ty::Const(_) => {}
                t => {
                    if matches!(t, Ty::Vec(_)) && self.f.ranges.m.get(id).copied().unwrap_or(false) {
                        return err(pos, format!("use of moved value `{}`", n));
                    }
                    let m = info.written.contains(n) && vr.mutable;
                    let ty = Ty::Ref(Box::new(t.clone()), m);
                    let vals = match &vr.kind {
                        Kind::Mem(p) => vec![(LTy::Ptr, p.clone())],
                        Kind::Alias(op, _) => {
                            if matches!(t, Ty::Slice(_)) {
                                let (p, l) = op.fat();
                                vec![(LTy::Ptr, p), (LTy::I(64), l)]
                            } else {
                                vec![(LTy::Ptr, op.clone())]
                            }
                        }
                        Kind::Ssa(_) => return err(pos, format!("cannot capture `{}` in `par for`", n)),
                    };
                    caps.push(Cap { name: n.clone(), ty, vals });
                }
            }
        }

        // --- вынесенное тело
        self.npar += 1;
        let id = self.npar;
        let hull = (rl.0.min(rh.0), rl.1.max(rh.1));
        let hw = fit(hull.0, hull.1);
        let hi_root = match &hi.k {
            EK::Call(p, _, a) if p.len() == 1 && p[0] == "len" && a.len() == 1 => match &a[0].k {
                EK::Path(q) if q.len() == 1 && caps.iter().any(|c| c.name == q[0]) => Some(q[0].clone()),
                _ => None,
            },
            _ => None,
        };
        let saved = std::mem::replace(&mut self.f, FnState::new());
        self.f.bind = saved.bind.clone();
        self.f.fast = saved.fast;
        self.f.fn_name = format!("{}::par", saved.fn_name);
        let body_ll = format!("par.{}.body", id);
        let r = self.par_body(&caps, var, body, hull, hi_root, &body_ll, pos);
        self.f = saved;
        r?;

        // --- обёртка entry(env, lo, hi)
        let fields: Vec<LTy> = caps.iter().flat_map(|c| c.vals.iter().map(|(lt, _)| lt.clone())).collect();
        let st = LTy::Struct(fields);
        let named = |s: &str| Opd::Named(s.to_string());
        let mut ins = vec![];
        let mut args: Vec<Arg> = vec![];
        let mut k = 0;
        for c in &caps {
            for (lt, _) in &c.vals {
                ins.push(tir::Inst::Gep { dst: named(&format!("g{}", k)), ty: st.clone(), ptr: named("env"), idx: vec![(32, Opd::Int(0)), (32, Opd::Int(k))] });
                ins.push(tir::Inst::Load { dst: named(&format!("v{}", k)), ty: lt.clone(), ptr: named(&format!("g{}", k)) });
                args.push(Arg::new(lt.clone(), named(&format!("v{}", k))));
                k += 1;
            }
        }
        if hw < 64 {
            ins.push(tir::Inst::Cast { dst: named("lo.t"), op: CastOp::Trunc, from: LTy::I(64), v: named("lo"), to: LTy::I(hw) });
            ins.push(tir::Inst::Cast { dst: named("hi.t"), op: CastOp::Trunc, from: LTy::I(64), v: named("hi"), to: LTy::I(hw) });
            args.push(Arg::new(LTy::I(hw), named("lo.t")));
            args.push(Arg::new(LTy::I(hw), named("hi.t")));
        } else {
            args.push(Arg::new(LTy::I(64), named("lo")));
            args.push(Arg::new(LTy::I(64), named("hi")));
        }
        ins.push(tir::Inst::Call { dst: None, ret: LTy::Void, callee: Callee::Func(body_ll.clone()), args, fast: false });
        let p = |ty: LTy, n: &str| tir::Param { ty, name: named(n), attrs: tir::ParamAttrs::default() };
        self.module.funcs.push(tir::Func {
            name: format!("par.{}.entry", id),
            ret: LTy::Void,
            params: vec![p(LTy::Ptr, "env"), p(LTy::I(64), "lo"), p(LTy::I(64), "hi")],
            allocas: vec![],
            blocks: vec![tir::Block { label: "entry".into(), ins, term: Some(Term::Ret(None)) }],
        });

        // --- вызов из родителя
        let env = self.tmp();
        self.f.allocas.push(tir::Alloca { dst: env.clone(), ty: st.clone(), align: 8 });
        let mut k = 0;
        for c in &caps {
            for (lt, op) in &c.vals {
                let g = self.gep(st.clone(), &env, vec![(32, Opd::Int(0)), (32, Opd::Int(k))]);
                self.store(lt.clone(), op.clone(), &g);
                k += 1;
            }
        }
        let lo64 = self.int_conv(&lv, 64);
        let hi64 = self.int_conv(&hv, 64);
        self.call_rt(Rt::ParFor, vec![Arg::new(LTy::Ptr, Opd::Global(format!("par.{}.entry", id))), Arg::new(LTy::Ptr, env), Arg::new(LTy::I(64), lo64), Arg::new(LTy::I(64), hi64)]);
        Ok(V::unit())
    }

    /// Компилирует вынесенное тело `par.N.body`: параметры получают `noalias`, цикл идёт по куску `[lo, hi)`.
    pub(crate) fn par_body(&mut self, caps: &[Cap], var: &str, body: &Block, hull: Rg, hi_root: Option<String>, ll: &str, pos: Pos) -> R<()> {
        let mut params: Vec<tir::Param> = vec![];
        self.push_scope();
        for c in caps {
            self.bind_param(&c.name, &c.ty, false, &mut params, pos)?;
        }
        let hty = Ty::Int(hull.0, hull.1);
        self.bind_param("__par_lo", &hty, false, &mut params, pos)?;
        self.bind_param("__par_hi", &hty, false, &mut params, pos)?;
        self.f.par_hi = hi_root.map(|x| ("__par_hi".to_string(), x));
        let path = |n: &str| Expr { k: EK::Path(vec![n.to_string()]), pos };
        let forx = Expr { k: EK::For(var.to_string(), Box::new(path("__par_lo")), Box::new(path("__par_hi")), false, body.clone()), pos };
        let v = self.expr(&forx, None)?;
        if v.ty != Ty::Never {
            self.emit_return(V::unit(), pos)?;
        }
        self.pop_scope();
        self.finish_fn(LTy::Void, ll, params);
        let _ = HashMap::<u8, u8>::new();
        Ok(())
    }
}
