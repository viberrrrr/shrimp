//! Приведение значений к целевому типу: проверка диапазонов (`range_check`),
//! доказательство «значение всегда/никогда не подходит» и расширение целых.

use crate::prelude::*;

impl Compiler {
    /// Значение-заглушка для недостижимого кода: нужного типа, но без смысла.
    pub fn dead_value(&self, to: &Ty) -> V {
        match to {
            Ty::Int(l, h) => V { op: Opd::Undef, ty: to.clone(), bits: fit(*l, *h), sg: *l < 0, lit: false },
            Ty::Array(..) | Ty::Adt(..) | Ty::Vec(..) => V::plain(Opd::Null, to.clone()),
            Ty::Unit => V::unit(),
            Ty::Ref(i, _) if matches!(**i, Ty::Slice(_)) => V::plain(Opd::Fat(Box::new(Opd::Null), Box::new(Opd::Int(0))), to.clone()),
            Ty::Ref(..) => V::plain(Opd::Null, to.clone()),
            _ => V::plain(Opd::Undef, to.clone()),
        }
    }

    /// Проверяет, что значение лежит в диапазоне `t`: доказано — ничего не печатает; заведомо ложно — ошибка компиляции; иначе проверка при выполнении (ловушка `code`).
    pub fn range_check(&mut self, v: &V, t: Rg, code: u32, pos: Pos) -> R<()> {
        let r = v.ty.range().unwrap();
        if let Some(c) = v.is_const() {
            if c < t.0 || c > t.1 {
                if let Some(m) = self.refine_msg(c, t, "value") {
                    return err(pos, m);
                }
                return err(pos, format!("constant {} is out of range [{}, {}]\n= label: {} is not in [{}, {}]\n= fix: use a value between {} and {}", c, t.0, t.1, c, t.0, t.1, t.0, t.1));
            }
            return Ok(());
        }
        let (what, fix) = match code {
            2 => (
                format!("array index in [{}, {}] may leave 0..={}", r.0, r.1, t.1),
                "narrow the index type (`int<0, N-1>`), guard it with `if i < N`, or loop with `for i in 0..N`".to_string(),
            ),
            _ => (
                format!("value in [{}, {}] must fit [{}, {}]", r.0, r.1, t.0, t.1),
                "narrow an operand's type (e.g. `int<0, 99>`), guard with an `if` on the range, or use a wrapping operator (`+%`, `-%`, `*%`) if wraparound is intended".to_string(),
            ),
        };
        self.audit_check(pos, code, what, fix);
        let bits = v.bits;
        let mut conds = vec![];
        if t.0 > r.0 {
            let c = self.icmp(if v.sg { IPred::Sge } else { IPred::Uge }, bits, v.op.clone(), Opd::Int(t.0));
            conds.push(c);
        }
        if t.1 < r.1 {
            let c = self.icmp(if v.sg { IPred::Sle } else { IPred::Ule }, bits, v.op.clone(), Opd::Int(t.1));
            conds.push(c);
        }
        let ok = if conds.len() == 2 {
            self.bin(BinOp::And, Flags::NONE, 1, conds[0].clone(), conds[1].clone())
        } else {
            conds[0].clone()
        };
        self.trap_unless(&ok, code);
        Ok(())
    }

    /// Приводит значение к целевому типу `to` (расширение диапазона, ссылки, срезы) или объясняет, почему нельзя.
    pub fn coerce(&mut self, v: V, to: &Ty, what: &str, pos: Pos) -> R<V> {
        if v.ty == Ty::Never {
            return Ok(self.dead_value(to));
        }
        let vt = v.ty.clone();
        match (&vt, to) {
            (Ty::Int(a, b), Ty::Int(l, h)) => {
                let (r, t) = ((*a, *b), (*l, *h));
                let tb = fit(*l, *h);
                let mut v = v;
                if subset(r, t) {
                    self.stats.range_proven += 1;
                } else {
                    let ix = match inter(r, t) {
                        Some(x) => x,
                        None => {
                            if a == b {
                                if let Some(m) = self.refine_msg(*a, t, what) {
                                    return err(pos, m);
                                }
                            }
                            return err(pos, format!("{}: value {} can never fit `{}`\n= label: {} is outside `{}`\n= help: `{}` accepts only {}", what, if a == b { a.to_string() } else { format!("in range [{}, {}]", a, b) }, to.name(), if a == b { a.to_string() } else { format!("[{}, {}]", a, b) }, to.name(), to.name(), match to.range() { Some(r) => format!("[{}, {}]", r.0, r.1), None => "other values".into() }));
                        }
                    };
                    self.range_check(&v, t, 1, pos)?;
                    self.stats.range_checked += 1;
                    v.ty = Ty::Int(ix.0, ix.1);
                }
                let op = if v.is_const().is_some() { v.op.clone() } else { self.int_conv(&v, tb) };
                Ok(V { op, ty: v.ty.clone(), bits: tb, sg: *l < 0, lit: false })
            }
            (a, b) if a == b => Ok(v),
            (Ty::Ref(a, m1), Ty::Ref(b, m2)) if a == b && (*m1 || !*m2) => Ok(V { ty: to.clone(), ..v }),
            (Ty::Ref(a, m1), Ty::Ref(b, m2)) if matches!(**b, Ty::Slice(_)) && (*m1 || !*m2) => {
                let se = if let Ty::Slice(e) = &**b { (**e).clone() } else { unreachable!() };
                match &**a {
                    Ty::Array(e, n) if **e == se => Ok(V { op: Opd::Fat(Box::new(v.op.clone()), Box::new(Opd::Int(*n as i128))), ty: to.clone(), ..v }),
                    Ty::Vec(e) if **e == se => {
                        let p = self.vec_field(&v.op, 0);
                        let l = self.vec_field(&v.op, 1);
                        Ok(V { op: Opd::Fat(Box::new(p), Box::new(l)), ty: to.clone(), ..v })
                    }
                    _ => err(pos, format!("{}: expected `{}`, found `{}`\n= label: this is `{}`", what, to.name(), vt.name(), vt.name())),
                }
            }
            _ => err(pos, format!("{}: expected `{}`, found `{}`\n= label: expected `{}`, found `{}`{}", what, to.name(), v.ty.name(), to.name(), v.ty.name(),
                if v.ty.range().is_some() && to.range().is_some() { format!("\n= help: convert explicitly with `as {}`", to.name()) } else { String::new() })),
        }
    }
}
