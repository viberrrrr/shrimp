//! Литералы составных значений: массивы, структуры, варианты enum.

use crate::prelude::*;

impl Compiler {
    /// Литерал массива `[a, b, c]`.
    pub(crate) fn array_lit(&mut self, items: &[Expr], expect: Option<&Ty>, pos: Pos) -> R<V> {
        let exp_elem = if let Some(Ty::Array(e, n)) = expect {
            if *n as usize != items.len() {
                return err(pos, format!("array literal has {} element(s), expected {}", items.len(), n));
            }
            Some((**e).clone())
        } else {
            None
        };
        let mut vals = vec![];
        for it in items {
            let v = self.expr(it, exp_elem.as_ref())?;
            if v.ty == Ty::Never {
                return Ok(v);
            }
            vals.push(v);
        }
        let et = match exp_elem {
            Some(t) => t,
            None => match &vals[0].ty {
                Ty::Int(..) => {
                    let mut h = vals[0].ty.range().unwrap();
                    for v in &vals {
                        match v.ty.range() {
                            Some(r) => h = hull(h, r),
                            None => return err(pos, "array elements have different types"),
                        }
                    }
                    canon32(h.0, h.1).map_err(|m| format!("{}:{}: error: {}", pos.line, pos.col, m))?
                }
                t => t.clone(),
            },
        };
        let aty = Ty::Array(Box::new(et.clone()), items.len() as u64);
        let slot = self.alloca(&aty);
        let al = self.lty(&aty);
        for (i, v) in vals.into_iter().enumerate() {
            let v = self.coerce(v, &et, "array element", pos)?;
            let p = self.gep(al.clone(), &slot, vec![(64, Opd::Int(0)), (64, Opd::Int(i as i128))]);
            self.store_val(&p, &v, &et);
        }
        Ok(V::plain(slot, aty))
    }

    /// `[x; N]`: заполнение массива (для нулей — `memset`).
    pub(crate) fn array_repeat(&mut self, ve: &Expr, ne: &Expr, expect: Option<&Ty>, pos: Pos) -> R<V> {
        let bind = self.f.bind.clone();
        let n = self.ceval(ne, &bind)?;
        if n <= 0 {
            return err(pos, "array length must be positive");
        }
        let exp_elem = if let Some(Ty::Array(e, _)) = expect { Some((**e).clone()) } else { None };
        let v = self.expr(ve, exp_elem.as_ref())?;
        if v.ty == Ty::Never {
            return Ok(v);
        }
        let et = match exp_elem {
            Some(t) => t,
            None => match &v.ty {
                Ty::Int(l, h) => canon32(*l, *h).map_err(|m| format!("{}:{}: error: {}", pos.line, pos.col, m))?,
                t => t.clone(),
            },
        };
        let v = self.coerce(v, &et, "array element", pos)?;
        let aty = Ty::Array(Box::new(et.clone()), n as u64);
        let slot = self.alloca(&aty);
        let (esz, _) = self.size_align(&et);
        let is_zero = match &v.ty {
            Ty::Int(..) => v.is_const() == Some(0),
            Ty::F64 => v.op == Opd::Float(0f64.to_bits()),
            Ty::Bool => v.op == Opd::Bool(false),
            _ => false,
        };
        if is_zero {
            self.memset0(&slot, esz * n as u64);
        } else {
            // цикл заполнения
            let ctr = self.alloca(&Ty::Int(0, 1 << 40));
            self.store(LTy::I(64), Opd::Int(0), &ctr);
            let head = self.new_block("fill");
            let body = self.new_block("fillb");
            let exit = self.new_block("fille");
            self.br(head);
            self.set_cur(head);
            let i = self.load(LTy::I(64), &ctr);
            let c = self.icmp(IPred::Ult, 64, i.clone(), Opd::Int(n));
            self.cbr(&c, body, exit);
            self.set_cur(body);
            let al = self.lty(&aty);
            let p = self.gep(al, &slot, vec![(64, Opd::Int(0)), (64, i.clone())]);
            self.store_val(&p, &v, &et);
            let n2 = self.bin(BinOp::Add, Flags::NUW_NSW, 64, i, Opd::Int(1));
            self.store(LTy::I(64), n2, &ctr);
            self.br(head);
            self.set_cur(exit);
        }
        Ok(V::plain(slot, aty))
    }

    /// Литерал структуры (в том числе generic): проверка полей и вывод аргументов типа.
    pub(crate) fn struct_lit(&mut self, name: &str, targs: &[TypeExpr], fields: &[(String, Expr)], expect: Option<&Ty>, pos: Pos) -> R<V> {
        let sd = match self.structs.get(name).cloned() {
            Some(s) => s,
            None => return err(pos, format!("unknown struct `{}`", name)),
        };
        let mut bind = Bind::new();
        let fb = self.f.bind.clone();
        if !targs.is_empty() {
            if targs.len() != sd.generics.len() {
                return err(pos, "wrong number of generic arguments");
            }
            for (g, t) in sd.generics.iter().zip(targs) {
                let rt = self.resolve(t, &fb, false)?;
                bind.insert(g.name.clone(), rt);
            }
        } else if let Some(Ty::Adt(n, a)) = expect {
            if n == name {
                for (g, t) in sd.generics.iter().zip(a) {
                    bind.insert(g.name.clone(), t.clone());
                }
            }
        }
        for (f, _) in fields {
            if !sd.fields.iter().any(|(n, _)| n == f) {
                return err(pos, format!("struct `{}` has no field `{}`", name, f));
            }
        }
        for (f, _) in &sd.fields {
            if !fields.iter().any(|(n, _)| n == f) {
                return err(pos, format!("missing field `{}` in initializer of `{}`", f, name));
            }
        }
        let mut vals: Vec<(String, V)> = vec![];
        for (fname, fe) in fields {
            let fte = &sd.fields.iter().find(|(n, _)| n == fname).unwrap().1;
            let et = self.resolve(fte, &bind, false).ok();
            let v = self.expr(fe, et.as_ref())?;
            if v.ty == Ty::Never {
                return Ok(v);
            }
            self.unify(fte, &v.ty, &sd.generics, &mut bind, true);
            vals.push((fname.clone(), v));
        }
        let mut gargs = vec![];
        for g in &sd.generics {
            match bind.get(&g.name) {
                Some(t) => gargs.push(t.clone()),
                None => return err(pos, format!("cannot infer generic argument `{}` of `{}`", g.name, name)),
            }
        }
        let ty = Ty::Adt(name.to_string(), gargs);
        self.ensure_adt(&ty, pos)?;
        let (ll, ftys) = match &self.adts[&ty] {
            AdtInfo { kind: AdtKind::Struct(fs), ll, .. } => (ll.clone(), fs.clone()),
            _ => unreachable!(),
        };
        let slot = self.alloca(&ty);
        for (i, (fname, ft)) in ftys.iter().enumerate() {
            let v = vals.iter().find(|(n, _)| n == fname).unwrap().1.clone();
            let v = self.coerce(v, ft, &format!("field `{}`", fname), pos)?;
            let p = self.field_ptr(ll.clone(), &slot, i as u32);
            self.store_val(&p, &v, ft);
        }
        Ok(V::plain(slot, ty))
    }

    /// Конструктор варианта enum `E::V(args)`.
    pub(crate) fn enum_ctor(&mut self, en: &str, vn: &str, targs: &[TypeExpr], args: &[Expr], expect: Option<&Ty>, pos: Pos) -> R<V> {
        let ed = match self.enums.get(en).cloned() {
            Some(e) => e,
            None => return err(pos, format!("unknown enum `{}`", en)),
        };
        let vi = match ed.variants.iter().position(|(n, _)| n == vn) {
            Some(i) => i,
            None => return err(pos, format!("enum `{}` has no variant `{}`", en, vn)),
        };
        let payload = ed.variants[vi].1.clone();
        if payload.len() != args.len() {
            return err(pos, format!("variant `{}::{}` takes {} argument(s), got {}", en, vn, payload.len(), args.len()));
        }
        let mut bind = Bind::new();
        let fb = self.f.bind.clone();
        if !targs.is_empty() {
            for (g, t) in ed.generics.iter().zip(targs) {
                let rt = self.resolve(t, &fb, false)?;
                bind.insert(g.name.clone(), rt);
            }
        } else if let Some(Ty::Adt(n, a)) = expect {
            if n == en {
                for (g, t) in ed.generics.iter().zip(a) {
                    bind.insert(g.name.clone(), t.clone());
                }
            }
        }
        let mut vals = vec![];
        for (a, pte) in args.iter().zip(payload.iter()) {
            let et = self.resolve(pte, &bind, false).ok();
            let v = self.expr(a, et.as_ref())?;
            if v.ty == Ty::Never {
                return Ok(v);
            }
            self.unify(pte, &v.ty, &ed.generics, &mut bind, true);
            vals.push(v);
        }
        let mut gargs = vec![];
        for g in &ed.generics {
            match bind.get(&g.name) {
                Some(t) => gargs.push(t.clone()),
                None => return err(pos, format!("cannot infer generic argument `{}` of `{}` (annotate the type)", g.name, en)),
            }
        }
        let ty = Ty::Adt(en.to_string(), gargs);
        self.ensure_adt(&ty, pos)?;
        let (ll, ftys) = match &self.adts[&ty] {
            AdtInfo { kind: AdtKind::Enum(vs), ll, .. } => (ll.clone(), vs[vi].1.clone()),
            _ => unreachable!(),
        };
        let slot = self.alloca(&ty);
        let tp = self.field_ptr(ll.clone(), &slot, 0);
        self.store(LTy::I(32), Opd::Int(vi as i128), &tp);
        if !ftys.is_empty() {
            let base = self.field_ptr(ll.clone(), &slot, 1);
            let mut off = 0u64;
            for (v, ft) in vals.into_iter().zip(ftys.iter()) {
                let (fs, fa) = self.size_align(ft);
                off = align_up(off, fa);
                let v = self.coerce(v, ft, "variant field", pos)?;
                let p = self.gep(LTy::I(8), &base, vec![(64, Opd::Int(off as i128))]);
                self.store_val(&p, &v, ft);
                off += fs;
            }
        }
        Ok(V::plain(slot, ty))
    }
}
