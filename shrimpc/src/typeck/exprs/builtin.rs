//! Встроенные функции (`len`, `push`, `assert`, `println`, `min`/`max`, `sqrt`…)
//! и строковые литералы.

use crate::prelude::*;

impl Compiler {
    /// Строковый литерал с завершающим нулём (для C-функций).
    pub(crate) fn str_global_z(&mut self, s: &str) -> Opd {
        self.nstr += 1;
        let name = format!("str.{}", self.nstr);
        let mut bytes = s.as_bytes().to_vec();
        bytes.push(0);
        self.module.globals.push(tir::Global::Str { name: name.clone(), bytes });
        Opd::Global(name)
    }

    /// Размещает строковый литерал в глобальной константе; возвращает имя и длину.
    pub(crate) fn str_global(&mut self, s: &str) -> (Opd, usize) {
        self.nstr += 1;
        let name = format!("str.{}", self.nstr);
        self.module.globals.push(tir::Global::Str { name: name.clone(), bytes: s.as_bytes().to_vec() });
        (Opd::Global(name), s.len())
    }

    /// Встроенные функции: `len`, `push`, `assert`, `panic`, `print`, `println`, `min`, `max`, `sqrt`…; `None`, если имя не встроенное.
    pub(crate) fn builtin(&mut self, name: &str, args: &[Expr], expect: Option<&Ty>, pos: Pos) -> R<Option<V>> {
        match name {
            "print" | "println" => {
                for a in args {
                    if let EK::Str(s) = &a.k {
                        let (g, n) = self.str_global(s);
                        self.call_rt(Rt::PrintStr, vec![Arg::new(LTy::Ptr, g), Arg::new(LTy::I(64), Opd::Int(n as i128))]);
                        continue;
                    }
                    if let EK::AddrOf(..) = &a.k {
                        // `println(&buf)`, `println(&src[a..b])`: байты как текст
                        let pt = Ty::Ref(Box::new(Ty::Slice(Box::new(Ty::Int(0, 255)))), false);
                        let (v, _) = self.arg(a, Some(&pt))?;
                        if v.ty == Ty::Never {
                            return Ok(Some(v));
                        }
                        let v = self.coerce(v, &pt, "print argument (only byte slices can be printed by reference)", a.pos)?;
                        let (p, l) = v.op.fat();
                        self.call_rt(Rt::PrintStr, vec![Arg::new(LTy::Ptr, p), Arg::new(LTy::I(64), l)]);
                        continue;
                    }
                    let v = self.expr(a, None)?;
                    match &v.ty {
                        Ty::Never => return Ok(Some(v)),
                        Ty::Int(l, h) => {
                            if subset((*l, *h), I64.range().unwrap()) {
                                let o = self.int_conv(&v, 64);
                                self.call_rt(Rt::PrintI64, vec![Arg::new(LTy::I(64), o)]);
                            } else if subset((*l, *h), (0, (1i128 << 64) - 1)) {
                                let o = self.int_conv(&v, 64);
                                self.call_rt(Rt::PrintU64, vec![Arg::new(LTy::I(64), o)]);
                            } else {
                                return err(a.pos, "cannot print an integer wider than 64 bits");
                            }
                        }
                        Ty::F64 => {
                            let o = self.opnd(&v);
                            self.call_rt(Rt::PrintF64, vec![Arg::new(LTy::F64, o)]);
                        }
                        Ty::Bool => {
                            let t = self.icast(CastOp::ZExt, LTy::I(1), v.op.clone(), LTy::I(32));
                            self.call_rt(Rt::PrintBool, vec![Arg::new(LTy::I(32), t)]);
                        }
                        t => return err(a.pos, format!("cannot print a value of type `{}`", t.name())),
                    }
                }
                if name == "println" {
                    self.call_rt(Rt::PrintNl, vec![]);
                }
                Ok(Some(V::unit()))
            }
            "assert" => {
                if args.len() != 1 {
                    return err(pos, "assert takes one argument");
                }
                let (c, f) = self.cond(&args[0])?;
                if !(c.ty == Ty::Bool && c.op == Opd::Bool(true)) {
                    self.audit_check(pos, 4, format!("assert({})", show(&args[0])), "an explicit `assert`; if the compiler can prove it, the check disappears".to_string());
                }
                self.trap_unless(&c.op, 4);
                self.apply_pos(&f);
                Ok(Some(V::unit()))
            }
            "len" => {
                if args.len() != 1 {
                    return err(pos, "len takes one argument");
                }
                let id = match &args[0].k {
                    EK::Path(p) if p.len() == 1 => match self.lookup(&p[0]) {
                        Some(i) => i,
                        None => return err(pos, format!("unknown variable `{}`", p[0])),
                    },
                    _ => return err(pos, "len expects a variable: len(a)"),
                };
                let var = self.f.vars[id].clone();
                if matches!(var.ty, Ty::Vec(_)) && self.f.ranges.m[id] {
                    return err(pos, format!("use of moved value `{}`\n= label: `{}` used here after being moved{}\n= help: Vec is not Copy; lend it with `&{}` / `&mut {}` instead of moving it", var.name, var.name, self.moved_note(id), var.name, var.name));
                }
                let lenop = match (&var.kind, &var.ty) {
                    (_, Ty::Array(_, n)) => return Ok(Some(V::konst(*n as i128))),
                    (Kind::Mem(p), Ty::Vec(_)) | (Kind::Alias(p, _), Ty::Vec(_)) => self.vec_field(p, 1),
                    (Kind::Alias(p, _), Ty::Slice(_)) => p.fat().1,
                    _ => return err(pos, format!("len expects an array, a slice or a Vec, found `{}`", var.ty.name())),
                };
                Ok(Some(V::int(lenop, (0, 1 << 40), 64)))
            }
            "push" => {
                if args.len() != 2 {
                    return err(pos, "push takes (&mut vec, value)");
                }
                let (vv, ri) = self.arg(&args[0], None)?;
                let et = match &vv.ty {
                    Ty::Ref(inner, true) => match &**inner {
                        Ty::Vec(e) => (**e).clone(),
                        _ => return err(pos, "push expects `&mut` of a Vec"),
                    },
                    _ => return err(pos, "push expects `&mut v` where v is a Vec"),
                };
                let x = self.expr(&args[1], Some(&et))?;
                let x = self.coerce(x, &et, "pushed value", pos)?;
                let vp = vv.op.clone();
                let len = self.vec_field(&vp, 1);
                let cap = self.vec_field(&vp, 2);
                let full = self.icmp(IPred::Eq, 64, len.clone(), cap);
                let (gb, cb) = (self.new_block("grow"), self.new_block("pushc"));
                self.cbr(&full, gb, cb);
                self.set_cur(gb);
                let (sz, al) = self.size_align(&et);
                self.call_rt(Rt::VecGrow, vec![Arg::new(LTy::Ptr, vp.clone()), Arg::new(LTy::I(64), Opd::Int(sz as i128)), Arg::new(LTy::I(64), Opd::Int(al as i128))]);
                self.br(cb);
                self.set_cur(cb);
                let ptr = self.vec_field(&vp, 0);
                let el = self.lty(&et);
                let ep = self.gep(el, &ptr, vec![(64, len.clone())]);
                self.store_val(&ep, &x, &et);
                let nl = self.bin(BinOp::Add, Flags::NUW, 64, len, Opd::Int(1));
                let lp = self.field_ptr(LTy::VecHdr, &vp, 1);
                self.store(LTy::I(64), nl, &lp);
                if let Some(id) = ri.and_then(|r| r.root) {
                    self.f.ranges.forget_len(id);
                }
                Ok(Some(V::unit()))
            }
            "clock_ns" => {
                let t = self.icall(LTy::I(64), Callee::Rt(Rt::ClockNs), vec![]);
                Ok(Some(V::int(t, (0, (1i128 << 64) - 1), 64)))
            }
            "panic" => {
                self.trap(5);
                Ok(Some(V::never()))
            }
            "sqrt" | "fabs" | "floor" | "ceil" => {
                if args.len() != 1 {
                    return err(pos, format!("{} takes one argument", name));
                }
                let v = self.expr(&args[0], Some(&Ty::F64))?;
                if v.ty != Ty::F64 {
                    return err(pos, format!("{} expects f64", name));
                }
                let o = self.opnd(&v);
                let fast = self.f.fast;
                let fname: &'static str = match name {
                    "sqrt" => "sqrt",
                    "fabs" => "fabs",
                    "floor" => "floor",
                    _ => "ceil",
                };
                let t = self.call_f(LTy::F64, Callee::Intr(Intr::F64Un(fname, fast)), vec![Arg::new(LTy::F64, o)], fast);
                Ok(Some(V::plain(t, Ty::F64)))
            }
            "min" | "max" => {
                if args.len() != 2 {
                    return err(pos, format!("{} takes two arguments", name));
                }
                let a = self.expr(&args[0], expect)?;
                let b = self.expr(&args[1], expect)?;
                match (&a.ty, &b.ty) {
                    (Ty::Int(..), Ty::Int(..)) => {
                        let (ra, rb) = (a.ty.range().unwrap(), b.ty.range().unwrap());
                        let r = if name == "min" { (ra.0.min(rb.0), ra.1.min(rb.1)) } else { (ra.0.max(rb.0), ra.1.max(rb.1)) };
                        if let (Some(x), Some(y)) = (a.is_const(), b.is_const()) {
                            return Ok(Some(V::konst(if name == "min" { x.min(y) } else { x.max(y) })));
                        }
                        let (w, sg) = {
                            let sgn = a.sg || b.sg || r.0 < 0;
                            let w = a.bits.max(b.bits).max(fit(r.0, r.1));
                            if a.sg != b.sg && !a.is_const().is_some() && !b.is_const().is_some() { ((w * 2).min(128), true) } else { (w, sgn) }
                        };
                        let (x, y) = (self.int_conv(&a, w), self.int_conv(&b, w));
                        let pred = match (name, sg) {
                            ("min", true) => IPred::Slt,
                            ("min", false) => IPred::Ult,
                            (_, true) => IPred::Sgt,
                            (_, false) => IPred::Ugt,
                        };
                        let c = self.icmp(pred, w, x.clone(), y.clone());
                        let t = self.tmp();
                        self.push(tir::Inst::Select { dst: t.clone(), cond: c, ty: LTy::I(w), a: x, b: y });
                        Ok(Some(V { op: t, ty: Ty::Int(r.0, r.1), bits: w, sg: r.0 < 0 || (sg && r.0 < 0), lit: false }))
                    }
                    (Ty::F64, Ty::F64) => {
                        let f = if name == "min" { "minnum" } else { "maxnum" };
                        let (x, y) = (self.opnd(&a), self.opnd(&b));
                        let t = self.icall(LTy::F64, Callee::Intr(Intr::F64Bin(f)), vec![Arg::new(LTy::F64, x), Arg::new(LTy::F64, y)]);
                        Ok(Some(V::plain(t, Ty::F64)))
                    }
                    _ => err(pos, format!("{} expects two integers or two f64", name)),
                }
            }
            _ => Ok(None),
        }
    }
}
