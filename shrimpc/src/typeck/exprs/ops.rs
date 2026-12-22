//! Арифметика и сравнения: интервальная арифметика с устранением проверок переполнения,
//! деление, побитовые операции, сдвиги, обёртывающие операторы (`+%`) и приведения (`as`).

use crate::prelude::*;

impl Compiler {
    /// Бинарный оператор: арифметика, сравнения, логика; выбирает нужный обработчик.
    pub fn binop(&mut self, op: &str, a: V, b: V, pos: Pos) -> R<V> {
        if a.ty == Ty::Never || b.ty == Ty::Never {
            return Ok(V::never());
        }
        match (&a.ty, &b.ty) {
            (Ty::Int(..), Ty::Int(..)) => match op {
                "+" | "-" | "*" => self.arith_int(op, a, b, pos),
                "/" | "%" => self.divmod(op, a, b, pos),
                "&" | "|" | "^" => self.bitop(op, a, b, pos),
                "<<" | ">>" => self.shift(op, a, b, pos),
                "+%" | "-%" | "*%" => self.wrap_op(op, a, b, pos),
                _ => err(pos, format!("operator `{}` is not supported for integers", op)),
            },
            (Ty::F64, Ty::F64) => {
                let fop = match op {
                    "+" => FBinOp::Add,
                    "-" => FBinOp::Sub,
                    "*" => FBinOp::Mul,
                    "/" => FBinOp::Div,
                    _ => return err(pos, format!("operator `{}` is not supported for f64", op)),
                };
                let t = self.fbin(fop, a.op.clone(), b.op.clone());
                Ok(V::plain(t, Ty::F64))
            }
            (Ty::Bool, Ty::Bool) => {
                let bop = match op {
                    "&" => BinOp::And,
                    "|" => BinOp::Or,
                    "^" => BinOp::Xor,
                    _ => return err(pos, format!("operator `{}` is not supported for bool", op)),
                };
                let t = self.bin(bop, Flags::NONE, 1, a.op.clone(), b.op.clone());
                Ok(V::plain(t, Ty::Bool))
            }
            (x, y) => err(pos, format!("mismatched operand types for `{}`: `{}` and `{}`", op, x.name(), y.name())),
        }
    }

    /// `+ - *` над интервалами: результат точного диапазона; проверка переполнения только если интервал выходит за тип.
    pub fn arith_int(&mut self, op: &str, a: V, b: V, pos: Pos) -> R<V> {
        let (ra, rb) = (a.ty.range().unwrap(), b.ty.range().unwrap());
        let r = match rng_arith(op, ra, rb) {
            Some(r) => r,
            None => return err(pos, "intermediate value exceeds 128 bits; narrow the operands or use a wrapping operator (+% -% *%)"),
        };
        if let (Some(x), Some(y)) = (a.is_const(), b.is_const()) {
            let v = match op {
                "+" => x + y,
                "-" => x - y,
                _ => x * y,
            };
            return Ok(V::konst(v));
        }
        let w = fit(r.0, r.1).max(a.bits).max(b.bits);
        let x = self.int_conv(&a, w);
        let y = self.int_conv(&b, w);
        let bop = match op {
            "+" => BinOp::Add,
            "-" => BinOp::Sub,
            _ => BinOp::Mul,
        };
        let flags = Flags { nsw: w >= 128 || subset(r, bits_full(w, true)), nuw: ra.0 >= 0 && rb.0 >= 0 && r.0 >= 0 };
        let t = self.bin(bop, flags, w, x, y);
        Ok(V::int(t, r, w))
    }

    /// `/` и `%`: доказывает, что делитель не ноль, иначе ставит проверку (ловушка 3).
    pub(crate) fn divmod(&mut self, op: &str, a: V, b: V, pos: Pos) -> R<V> {
        let (ra, rb) = (a.ty.range().unwrap(), b.ty.range().unwrap());
        if rb == (0, 0) {
            return err(pos, "division by zero\n= label: the divisor is always 0");
        }
        // диапазон результата
        let mut divs = vec![];
        for d in [rb.0, rb.1, -1, 1] {
            if d != 0 && d >= rb.0 && d <= rb.1 {
                divs.push(d);
            }
        }
        let r: Rg = if op == "/" {
            let mut c = vec![];
            for &d in &divs {
                for &n in &[ra.0, ra.1] {
                    c.push(n.checked_div(d).unwrap_or(i128::MAX));
                }
            }
            (*c.iter().min().unwrap(), *c.iter().max().unwrap())
        } else {
            let m = divs.iter().map(|d| d.abs()).max().unwrap() - 1;
            let lo = if ra.0 < 0 { -(m.min(-ra.0)) } else { 0 };
            let hi = if ra.1 > 0 { m.min(ra.1) } else { 0 };
            (lo, hi)
        };
        if let (Some(x), Some(y)) = (a.is_const(), b.is_const()) {
            return Ok(V::konst(if op == "/" { x / y } else { x % y }));
        }
        // проверка делителя на ноль
        if rb.0 <= 0 && rb.1 >= 0 {
            let bits = b.bits;
            let c = self.icmp(IPred::Ne, bits, b.op.clone(), Opd::Int(0));
            self.audit_check(pos, 3, format!("divisor in [{}, {}] may be 0", rb.0, rb.1), "guard with `if d != 0`, or give the divisor a type that excludes 0 (`int<1, N>`)".to_string());
            self.trap_unless(&c, 3);
            self.stats.div_checked += 1;
        }
        let nonneg = ra.0 >= 0 && rb.0 >= 0;
        let w = if nonneg {
            a.bits.max(b.bits).max(fit(r.0, r.1))
        } else {
            let mut w = fit_signed(ra.0, ra.1).max(fit_signed(rb.0, rb.1)).max(fit_signed(r.0, r.1));
            if rb.0 <= -1 {
                let neg = (-ra.1, -ra.0);
                w = w.max(fit_signed(neg.0, neg.1));
            }
            w
        };
        if w > 64 {
            return err(pos, "division operands are wider than 64 bits; narrow them first (e.g. use `-%` or `as`)");
        }
        let x = self.int_conv(&a, w);
        let y = self.int_conv(&b, w);
        let bop = match (op, nonneg) {
            ("/", true) => BinOp::UDiv,
            ("/", false) => BinOp::SDiv,
            (_, true) => BinOp::URem,
            (_, false) => BinOp::SRem,
        };
        let t = self.bin(bop, Flags::NONE, w, x, y);
        Ok(V::int(t, r, w))
    }

    /// `& | ^`: для неотрицательных операндов `&` не больше меньшего из них, `|` и `^` — до ближайшей степени двойки минус один.
    pub(crate) fn bitop(&mut self, op: &str, a: V, b: V, pos: Pos) -> R<V> {
        let (ra, rb) = (a.ty.range().unwrap(), b.ty.range().unwrap());
        let w = a.bits.max(b.bits);
        let r: Rg = if ra.0 >= 0 && rb.0 >= 0 {
            if op == "&" {
                (0, ra.1.min(rb.1))
            } else {
                let m = ra.1.max(rb.1);
                let mut p = 1i128;
                while p <= m {
                    p <<= 1;
                }
                (0, p - 1)
            }
        } else if op == "&" && ra.0 >= 0 {
            (0, ra.1)
        } else if op == "&" && rb.0 >= 0 {
            (0, rb.1)
        } else {
            let (lo, hi) = bits_full(w, true);
            (lo, hi)
        };
        if let (Some(x), Some(y)) = (a.is_const(), b.is_const()) {
            return Ok(V::konst(match op {
                "&" => x & y,
                "|" => x | y,
                _ => x ^ y,
            }));
        }
        let w = w.max(fit(r.0, r.1));
        let (x, y) = (self.int_conv(&a, w), self.int_conv(&b, w));
        let bop = match op {
            "&" => BinOp::And,
            "|" => BinOp::Or,
            _ => BinOp::Xor,
        };
        let t = self.bin(bop, Flags::NONE, w, x, y);
        let _ = pos;
        Ok(V::int(t, r, w))
    }

    /// `<<` и `>>`: константы сворачиваются, иначе величина сдвига должна быть доказуемо в допустимых пределах (или ставится проверка).
    pub(crate) fn shift(&mut self, op: &str, a: V, b: V, pos: Pos) -> R<V> {
        let ra = a.ty.range().unwrap();
        if let (Some(x), Some(y)) = (a.is_const(), b.is_const()) {
            if !(0..100).contains(&y) {
                return err(pos, "shift amount out of range");
            }
            return Ok(V::konst(if op == "<<" { x << y } else { x >> y }));
        }
        let rb0 = b.ty.range().unwrap();
        let kmax_allowed: i128 = if op == "<<" { 126 } else { (a.bits as i128) - 1 };
        let kt = Ty::Int(0, kmax_allowed);
        let k = self.coerce(b, &kt, "shift amount", pos)?;
        let rb = k.ty.range().unwrap();
        let _ = rb0;
        let r: Rg = if op == "<<" {
            let c = [
                ra.0.checked_mul(1i128 << rb.0),
                ra.0.checked_mul(1i128 << rb.1.min(126)),
                ra.1.checked_mul(1i128 << rb.0),
                ra.1.checked_mul(1i128 << rb.1.min(126)),
            ];
            if c.iter().any(|x| x.is_none()) {
                return err(pos, "shift result may exceed 128 bits; mask or narrow the operand first");
            }
            let c: Vec<i128> = c.iter().map(|x| x.unwrap()).collect();
            (*c.iter().min().unwrap(), *c.iter().max().unwrap())
        } else {
            let c = [ra.0 >> rb.0, ra.0 >> rb.1, ra.1 >> rb.0, ra.1 >> rb.1];
            (*c.iter().min().unwrap(), *c.iter().max().unwrap())
        };
        let mut w = fit(r.0, r.1).max(a.bits);
        if op == "<<" {
            while (w as i128) <= rb.1 {
                w = if w >= 64 { 128 } else { w * 2 };
            }
        }
        let x = self.int_conv(&a, w);
        let kk = self.int_conv(&k, w);
        let bop = if op == "<<" {
            BinOp::Shl
        } else if ra.0 < 0 {
            BinOp::AShr
        } else {
            BinOp::LShr
        };
        let flags = if op == "<<" { Flags { nsw: subset(r, bits_full(w, true)), nuw: ra.0 >= 0 } } else { Flags::NONE };
        let t = self.bin(bop, flags, w, x, kk);
        Ok(V::int(t, r, w))
    }

    /// Обёртывающие операторы `+% -% *%`: арифметика по модулю ширины без проверок.
    pub(crate) fn wrap_op(&mut self, op: &str, a: V, b: V, pos: Pos) -> R<V> {
        let (ca, cb) = (a.lit, b.lit);
        let (bits, sg) = if !ca && !cb {
            if a.sg != b.sg {
                return err(pos, "wrapping operands must have the same signedness (use `as` to convert)");
            }
            (a.bits.max(b.bits), a.sg)
        } else if !ca {
            (a.bits, a.sg)
        } else if !cb {
            (b.bits, b.sg)
        } else {
            (32, true)
        };
        let full = bits_full(bits, sg);
        for v in [&a, &b] {
            if let Some(c) = v.is_const() {
                if c < full.0 || c > full.1 {
                    return err(pos, format!("constant {} does not fit the wrapping type", c));
                }
            }
        }
        let (x, y) = (self.int_conv(&a, bits), self.int_conv(&b, bits));
        let bop = match op {
            "+%" => BinOp::Add,
            "-%" => BinOp::Sub,
            _ => BinOp::Mul,
        };
        let t = self.bin(bop, Flags::NONE, bits, x, y);
        Ok(V { op: t, ty: Ty::Int(full.0, full.1), bits, sg, lit: false })
    }

    /// Приведение `as` между числовыми типами.
    pub(crate) fn cast(&mut self, v: V, to: &Ty, pos: Pos) -> R<V> {
        if v.ty == Ty::Never {
            return Ok(v);
        }
        match (&v.ty, to) {
            (Ty::Int(..), Ty::Int(l, h)) => {
                let canon = canon_list().iter().any(|(_, a, b)| a == l && b == h);
                if !canon {
                    return self.coerce(v, to, "checked cast", pos);
                }
                let tb = fit(*l, *h);
                let tsg = *l < 0;
                if let Some(c) = v.is_const() {
                    let m = 1i128 << tb;
                    let mut r = c.rem_euclid(m);
                    if tsg && r >= m / 2 {
                        r -= m;
                    }
                    return Ok(V::int(Opd::Int(r), (r, r), fit(r, r)));
                }
                let op = self.int_conv(&v, tb);
                Ok(V { op, ty: to.clone(), bits: tb, sg: tsg, lit: false })
            }
            (Ty::Int(..), Ty::F64) => {
                let t = self.icast(if v.sg { CastOp::SiToFp } else { CastOp::UiToFp }, LTy::I(v.bits), v.op.clone(), LTy::F64);
                Ok(V::plain(t, Ty::F64))
            }
            (Ty::F64, Ty::Int(l, h)) => {
                let w = fit(*l, *h);
                let canon = canon_list().iter().any(|(_, a, b)| a == l && b == h);
                if !canon {
                    return err(pos, "f64 can only be cast to a standard integer type (i8..i64, u8..u64)");
                }
                let t = self.icall(LTy::I(w), Callee::Intr(Intr::FpToIntSat { signed: *l < 0, w }), vec![Arg::new(LTy::F64, v.op.clone())]);
                Ok(V { op: t, ty: to.clone(), bits: w, sg: *l < 0, lit: false })
            }
            (Ty::Bool, Ty::Int(..)) => {
                let t = self.icast(CastOp::ZExt, LTy::I(1), v.op.clone(), LTy::I(8));
                let b = V { op: t, ty: Ty::Int(0, 1), bits: 8, sg: false, lit: false };
                self.coerce(b, to, "cast", pos)
            }
            (a, b) if a == b => Ok(v),
            (a, b) => err(pos, format!("cannot cast `{}` to `{}`", a.name(), b.name())),
        }
    }

    /// Сравнение значений: целые, `f64`, `bool`; даёт `i1`.
    pub(crate) fn compare(&mut self, op: &str, a: &V, b: &V, pos: Pos) -> R<V> {
        match (&a.ty, &b.ty) {
            (Ty::Int(..), Ty::Int(..)) => {
                let (ra, rb) = (a.ty.range().unwrap(), b.ty.range().unwrap());
                if let (Some(x), Some(y)) = (a.is_const(), b.is_const()) {
                    let r = match op {
                        "<" => x < y,
                        "<=" => x <= y,
                        ">" => x > y,
                        ">=" => x >= y,
                        "==" => x == y,
                        _ => x != y,
                    };
                    return Ok(V::plain(Opd::Bool(r), Ty::Bool));
                }
                let _ = (ra, rb);
                let (w, sg) = if a.is_const().is_some() && subset(a.ty.range().unwrap(), bits_full(b.bits, b.sg)) {
                    (b.bits, b.sg)
                } else if b.is_const().is_some() && subset(b.ty.range().unwrap(), bits_full(a.bits, a.sg)) {
                    (a.bits, a.sg)
                } else if a.sg == b.sg {
                    (a.bits.max(b.bits), a.sg)
                } else {
                    ((a.bits.max(b.bits) * 2).min(128), true)
                };
                let (x, y) = (self.int_conv(a, w), self.int_conv(b, w));
                let pred = match (op, sg) {
                    ("<", true) => IPred::Slt,
                    ("<", false) => IPred::Ult,
                    ("<=", true) => IPred::Sle,
                    ("<=", false) => IPred::Ule,
                    (">", true) => IPred::Sgt,
                    (">", false) => IPred::Ugt,
                    (">=", true) => IPred::Sge,
                    (">=", false) => IPred::Uge,
                    ("==", _) => IPred::Eq,
                    _ => IPred::Ne,
                };
                let t = self.icmp(pred, w, x, y);
                Ok(V::plain(t, Ty::Bool))
            }
            (Ty::F64, Ty::F64) => {
                let pred = match op {
                    "<" => FPred::Olt,
                    "<=" => FPred::Ole,
                    ">" => FPred::Ogt,
                    ">=" => FPred::Oge,
                    "==" => FPred::Oeq,
                    _ => FPred::Une,
                };
                let t = self.tmp();
                let fast = self.f.fast;
                self.push(tir::Inst::FCmp { dst: t.clone(), pred, fast, a: a.op.clone(), b: b.op.clone() });
                Ok(V::plain(t, Ty::Bool))
            }
            (Ty::Bool, Ty::Bool) if op == "==" || op == "!=" => {
                let t = self.icmp(if op == "==" { IPred::Eq } else { IPred::Ne }, 1, a.op.clone(), b.op.clone());
                Ok(V::plain(t, Ty::Bool))
            }
            (x, y) => err(pos, format!("cannot compare `{}` with `{}`", x.name(), y.name())),
        }
    }
}
