//! Вызовы функций: аргументы (в том числе `&`/`&mut` и срезы), проверка исключительности
//! ссылок на месте вызова, инстанцирование generic-функций.

use crate::prelude::*;

impl Compiler {
    /// Вычисляет аргумент: `&x`/`&mut x` дают ссылку и `RefInfo`; остальные — обычное значение.
    pub(crate) fn arg(&mut self, e: &Expr, expect: Option<&Ty>) -> R<(V, Option<RefInfo>)> {
        match &e.k {
            EK::AddrOf(inner, m) if matches!(inner.k, EK::Slice(..)) => self.slice_arg(inner, *m, e.pos),
            EK::AddrOf(inner, m) => {
                let p = self.place_auto(inner)?;
                if *m && !p.mutable {
                    return err(e.pos, "cannot take `&mut` of an immutable place");
                }
                let v = V::plain(p.ptr.clone(), Ty::Ref(Box::new(p.ty.clone()), *m));
                Ok((v, Some(RefInfo { root: p.root, path: p.path, m: *m })))
            }
            EK::Path(p) if p.len() == 1 => {
                if let Some(id) = self.lookup(&p[0]) {
                    if let Kind::Alias(ptr, m) = self.f.vars[id].kind.clone() {
                        let t = self.f.vars[id].ty.clone();
                        return Ok((V::plain(ptr, Ty::Ref(Box::new(t), m)), Some(RefInfo { root: Some(id), path: vec![], m })));
                    }
                }
                Ok((self.expr(e, expect)?, None))
            }
            _ => Ok((self.expr(e, expect)?, None)),
        }
    }

    /// Вызов функции: поиск, вывод generic, проверка аргументов, исключительности ссылок, предусловий, генерация `call` и обработка постусловий.
    pub(crate) fn call(&mut self, path: &[String], targs: &[TypeExpr], args: &[Expr], expect: Option<&Ty>, pos: Pos) -> R<V> {
        if path.len() == 2 && path[0] == "Vec" {
            return self.vec_ctor(&path[1], targs, args, expect, pos);
        }
        if path.len() == 2 {
            return self.enum_ctor(&path[0], &path[1], targs, args, expect, pos);
        }
        let name = &path[0];
        if !self.fns.contains_key(name) {
            if let Some(v) = self.builtin(name, args, expect, pos)? {
                return Ok(v);
            }
            return err(pos, format!("unknown function `{}`\n= label: no function with this name", name));
        }
        let def = self.fns.get(name).cloned().unwrap();
        if def.ext {
            return self.extern_call(&def, args, pos);
        }
        if args.len() != def.params.len() {
            return err(pos, format!("`{}` takes {} argument(s), got {}", name, def.params.len(), args.len()));
        }
        let mut bind = Bind::new();
        let fb = self.f.bind.clone();
        if !targs.is_empty() {
            if targs.len() != def.generics.len() {
                return err(pos, "wrong number of generic arguments");
            }
            for (g, t) in def.generics.iter().zip(targs) {
                let rt = self.resolve(t, &fb, false)?;
                bind.insert(g.name.clone(), rt);
            }
        }
        let mut vals: Vec<(V, Option<RefInfo>)> = vec![];
        for (i, a) in args.iter().enumerate() {
            let et = self.resolve(&def.params[i].ty, &bind, true).ok();
            let (v, ri) = self.arg(a, et.as_ref())?;
            if v.ty == Ty::Never {
                return Ok(v);
            }
            self.unify(&def.params[i].ty, &v.ty, &def.generics, &mut bind, true);
            vals.push((v, ri));
        }
        let mut targ_vec = vec![];
        for g in &def.generics {
            match bind.get(&g.name) {
                Some(t) => targ_vec.push(t.clone()),
                None => return err(pos, format!("cannot infer generic parameter `{}` of `{}`", g.name, name)),
            }
        }
        let (ptys, ret) = self.fn_sig(&def, &bind)?;
        let mut cargs = vec![];
        for ((v, ri), pt) in vals.iter().zip(ptys.iter()) {
            if let Ty::Ref(..) = pt {
                if ri.is_none() {
                    return err(pos, "reference parameters need an explicit `&x` / `&mut x` argument");
                }
            }
            cargs.push(self.coerce(v.clone(), pt, &format!("argument of `{}`", name), pos)?);
        }
        // эксклюзивность: &mut не может пересекаться с другими ссылками в том же вызове
        let infos: Vec<&RefInfo> = vals.iter().filter_map(|(_, r)| r.as_ref()).collect();
        for i in 0..infos.len() {
            for j in (i + 1)..infos.len() {
                let (a, b) = (infos[i], infos[j]);
                if (a.m || b.m) && a.root.is_some() && a.root == b.root {
                    let n = a.path.len().min(b.path.len());
                    let disjoint = (0..n).any(|k| a.path[k] != b.path[k] && a.path[k] != "[]" && b.path[k] != "[]");
                    if !disjoint {
                        let rn = self.f.vars[a.root.unwrap()].name.clone();
                        return err(pos, format!("aliasing violation: `{}` is passed by `&mut` and also by another reference in the same call\n= label: `{}` is borrowed mutably here, and again in this call\n= help: pass disjoint fields (`&mut p.x`, `&mut p.y`) or split the call in two", rn, rn));
                    }
                }
            }
        }
        self.call_pre(&def, name, args, &cargs, &ptys, pos)?;
        let ll = self.instantiate_fn(&def, bind.clone(), targ_vec)?;
        let mut parts: Vec<Arg> = vec![];
        let mut sret = None;
        if ret.is_agg() {
            let a = self.alloca(&ret);
            let (_, al) = self.size_align(&ret);
            parts.push(Arg { ty: LTy::Ptr, v: a.clone(), attr: ArgAttr::Sret(self.lty(&ret), al) });
            sret = Some(a);
        }
        for (v, pt) in cargs.iter().zip(ptys.iter()) {
            match pt {
                Ty::Array(..) | Ty::Adt(..) | Ty::Vec(..) => {
                    let tmp = self.alloca(pt);
                    self.memcpy(&tmp, &v.op, pt, false);
                    parts.push(Arg::new(LTy::Ptr, tmp));
                }
                Ty::Ref(inner, _) if matches!(**inner, Ty::Slice(_)) => {
                    let (p, l) = v.op.fat();
                    parts.push(Arg::new(LTy::Ptr, p));
                    parts.push(Arg::new(LTy::I(64), l));
                }
                Ty::Ref(..) => parts.push(Arg::new(LTy::Ptr, v.op.clone())),
                Ty::Unit => parts.push(Arg::new(LTy::Unit, Opd::Zero)),
                t => {
                    let l = self.lty(t);
                    parts.push(Arg::new(l, self.opnd(v)));
                }
            }
        }
        // &mut аргументы могли изменить переменные: сбросить знания о диапазонах
        for (v, ri) in &vals {
            if let (Ty::Ref(_, true), Some(r)) = (&v.ty, ri) {
                if let Some(id) = r.root {
                    if self.f.ranges[id].is_some() {
                        self.f.ranges[id] = self.f.vars[id].ty.range();
                    }
                    self.f.ranges.forget_len(id);
                }
            }
        }
        match &ret {
            Ty::Unit => {
                self.icall(LTy::Void, Callee::Func(ll), parts);
                Ok(V::unit())
            }
            t if t.is_agg() => {
                self.icall(LTy::Void, Callee::Func(ll), parts);
                Ok(V::plain(sret.unwrap(), ret.clone()))
            }
            t => {
                let l = self.lty(t);
                let r = self.icall(l, Callee::Func(ll), parts);
                let rv = match t {
                    Ty::Int(lo, hi) => V { op: r, ty: t.clone(), bits: fit(*lo, *hi), sg: *lo < 0, lit: false },
                    _ => V::plain(r, t.clone()),
                };
                self.call_post(&def, args, &cargs, &ptys, rv, pos)
            }
        }
    }

    /// Аргумент-срез: `&a[lo..hi]`, `&v`, `&arr`. Проверяет границы и строит пару `(ptr, len)`.
    pub(crate) fn slice_arg(&mut self, inner: &Expr, m: bool, pos: Pos) -> R<(V, Option<RefInfo>)> {
        let (base, lo, hi) = match &inner.k {
            EK::Slice(b, l, h) => (b, l, h),
            _ => unreachable!(),
        };
        let bp = self.place_auto(base)?;
        if m && !bp.mutable {
            return err(pos, "cannot take `&mut` of an immutable place");
        }
        let (ptr, len, et) = match &bp.ty {
            Ty::Array(e, n) => (bp.ptr.clone(), Opd::Int(*n as i128), (**e).clone()),
            Ty::Slice(e) => {
                let (p, l) = bp.ptr.fat();
                (p, l, (**e).clone())
            }
            Ty::Vec(e) => (self.vec_field(&bp.ptr, 0), self.vec_field(&bp.ptr, 1), (**e).clone()),
            t => return err(pos, format!("cannot slice `{}`", t.name())),
        };
        let lim = Ty::Int(0, 1 << 40);
        let lov = match lo {
            Some(x) => self.expr(x, None)?,
            None => V::konst(0),
        };
        let hiv = match hi {
            Some(x) => self.expr(x, None)?,
            None => V::int(len.clone(), (0, 1 << 40), 64),
        };
        let lov = self.coerce(lov, &lim, "slice start", pos)?;
        let hiv = self.coerce(hiv, &lim, "slice end", pos)?;
        let (l64, h64) = (self.opnd(&lov), self.opnd(&hiv));
        let c1 = self.icmp(IPred::Ule, 64, h64.clone(), len);
        let c2 = self.icmp(IPred::Ule, 64, l64.clone(), h64.clone());
        let ok = self.bin(BinOp::And, Flags::NONE, 1, c1, c2);
        self.audit_check(pos, 2, "sub-slice bounds `lo <= hi <= len` are checked at runtime".to_string(), "keep `hi` equal to `len(x)`, or guard the bounds with an `if`".to_string());
        self.trap_unless(&ok, 2);
        let el = self.lty(&et);
        let np = self.gep(el, &ptr, vec![(64, l64.clone())]);
        let nl = self.bin(BinOp::Sub, Flags::NUW, 64, h64, l64);
        let mut path = bp.path.clone();
        path.push("[]".into());
        let v = V::plain(Opd::Fat(Box::new(np), Box::new(nl)), Ty::Ref(Box::new(Ty::Slice(Box::new(et))), m));
        Ok((v, Some(RefInfo { root: bp.root, path, m })))
    }
}

impl Compiler {
    /// Вызов `extern fn`: допустимы фиксированные целые (8/16/32/64 бит), `f64`, `()` в результате,
    /// срезы `&[T]`/`&mut [T]` (в C уходит только указатель) и строковые литералы вместо `&[u8]`
    /// (с завершающим нулём). Результат C-функции принимается на веру: тип её значения — то, что объявлено.
    pub(crate) fn extern_call(&mut self, def: &Rc<FnDef>, args: &[Expr], pos: Pos) -> R<V> {
        if args.len() != def.params.len() {
            return err(pos, format!("`{}` takes {} argument(s), got {}", def.name, def.params.len(), args.len()));
        }
        let (ptys, ret) = self.fn_sig(def, &Bind::new())?;
        let cname = def.name.rsplit('.').next().unwrap().to_string();
        let ok_scalar = |t: &Ty| match t {
            Ty::Int(l, h) => matches!(fit(*l, *h), 8 | 16 | 32 | 64),
            Ty::F64 => true,
            _ => false,
        };
        for t in ptys.iter() {
            let good = ok_scalar(t) || matches!(t, Ty::Ref(i, _) if matches!(**i, Ty::Slice(_)));
            if !good {
                return err(def.pos, format!("extern fn `{}`: parameter type `{}` is not allowed\n= help: use fixed-width integers (u8, i32, u32, ...), f64 or a slice `&[T]` / `&mut [T]`", cname, t.name()));
            }
        }
        if !(ret == Ty::Unit || ok_scalar(&ret)) {
            return err(def.pos, format!("extern fn `{}`: result type `{}` is not allowed\n= help: return a fixed-width integer, f64 or nothing (for a C `bool` use `u8`)", cname, ret.name()));
        }
        let mut cargs: Vec<Arg> = vec![];
        let mut lparams: Vec<LTy> = vec![];
        let mut muts: Vec<usize> = vec![];
        for (a, pt) in args.iter().zip(ptys.iter()) {
            if let Ty::Ref(_, m) = pt {
                lparams.push(LTy::Ptr);
                if let (EK::Str(s), false) = (&a.k, *m) {
                    let g = self.str_global_z(s);
                    cargs.push(Arg::new(LTy::Ptr, g));
                    continue;
                }
                let (v, ri) = self.arg(a, Some(pt))?;
                if v.ty == Ty::Never {
                    return Ok(v);
                }
                if ri.is_none() {
                    return err(a.pos, "an `extern` slice argument needs an explicit `&x` / `&mut x`");
                }
                if let (true, Some(id)) = (*m, ri.as_ref().and_then(|r| r.root)) {
                    muts.push(id);
                }
                let v = self.coerce(v, pt, &format!("argument of `{}`", cname), a.pos)?;
                cargs.push(Arg::new(LTy::Ptr, v.op.fat().0));
            } else {
                let v = self.expr(a, Some(pt))?;
                if v.ty == Ty::Never {
                    return Ok(v);
                }
                let v = self.coerce(v, pt, &format!("argument of `{}`", cname), a.pos)?;
                let l = self.lty(pt);
                lparams.push(l.clone());
                cargs.push(Arg::new(l, self.opnd(&v)));
            }
        }
        for id in muts {
            if self.f.ranges[id].is_some() {
                self.f.ranges[id] = self.f.vars[id].ty.range();
            }
            self.f.ranges.forget_len(id);
        }
        let lret = if ret == Ty::Unit { LTy::Void } else { self.lty(&ret) };
        if !self.module.externs.iter().any(|e| e.name == cname) {
            self.module.externs.push(tir::Extern { name: cname.clone(), ret: lret.clone(), params: lparams });
        }
        if ret == Ty::Unit {
            self.icall(LTy::Void, Callee::Func(cname), cargs);
            return Ok(V::unit());
        }
        let r = self.icall(lret, Callee::Func(cname), cargs);
        Ok(match &ret {
            Ty::Int(lo, hi) => V { op: r, ty: ret.clone(), bits: fit(*lo, *hi), sg: *lo < 0, lit: false },
            _ => V::plain(r, ret.clone()),
        })
    }
}
