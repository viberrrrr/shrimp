//! Условия: вычисление булевых выражений вместе с фактами, которые они дают веткам
//! (`Facts`), и попытка доказать условие статически (`prove`).

use crate::prelude::*;

impl Compiler {
    /// Вычисляет условие и возвращает значение вместе с фактами для веток (`Facts`).
    pub fn cond(&mut self, e: &Expr) -> R<(V, Facts)> {
        let r = self.cond_inner(e)?;
        if !matches!(&e.k, EK::Binary("<" | "<=" | ">" | ">=" | "==" | "!=", _, _)) {
            self.f.last_decision = None;
        }
        Ok(r)
    }

    /// Доказывает условие; Some(true) — всегда истинно, Some(false) — всегда ложно.
    pub fn prove(&mut self, c: &Expr) -> R<(Option<bool>, V, Facts)> {
        self.f.last_decision = None;
        let (v, f) = self.cond(c)?;
        let mut d = self.f.last_decision.take();
        if d.is_none() && v.ty == Ty::Bool {
            if v.op == Opd::Bool(true) {
                d = Some(true);
            } else if v.op == Opd::Bool(false) {
                d = Some(false);
            }
        }
        Ok((d, v, f))
    }

    /// Ядро `cond`: разбирает `&&`, `||`, `!`, сравнения и извлекает из них факты о диапазонах, длинах и разностях.
    pub fn cond_inner(&mut self, e: &Expr) -> R<(V, Facts)> {
        let pos = e.pos;
        match &e.k {
            EK::Binary(op @ ("<" | "<=" | ">" | ">=" | "==" | "!="), l, r) => {
                let a = self.expr(l, None)?;
                let b = self.expr(r, None)?;
                if a.ty == Ty::Never || b.ty == Ty::Never {
                    return Ok((V::plain(Opd::Bool(false), Ty::Bool), Facts::none()));
                }
                let v = self.compare(op, &a, &b, pos)?;
                let mut facts = Facts::none();
                if let (Ty::Int(al, ah), Ty::Int(bl, bh)) = (&a.ty, &b.ty) {
                    let (ia, ib) = (self.var_of(l), self.var_of(r));
                    let (ra, rb) = ((*al, *ah), (*bl, *bh));
                    let (pa, pb) = cmp_constrain(op, ra, rb);
                    let (na, nb) = cmp_constrain(negate_cmp(op), ra, rb);
                    if let Some(i) = ia {
                        facts.pos.push((i, pa));
                        facts.neg.push((i, na));
                    }
                    if let Some(i) = ib {
                        facts.pos.push((i, pb));
                        facts.neg.push((i, nb));
                    }
                }
                if let (Some(x), Some(y)) = (self.len_root(l), self.len_root(r)) {
                    if x != y {
                        if *op == "==" {
                            facts.epos.push((x, y));
                        } else if *op == "!=" {
                            facts.eneg.push((x, y));
                        }
                    }
                }
                if let Some((i, x, rel)) = self.bound_rel(op, l, r) {
                    if rel == "<" {
                        facts.bpos.push((i, x));
                    } else if rel == ">=" {
                        facts.bneg.push((i, x));
                    }
                }
                // разностные ограничения: `a + oa  op  b + ob`
                if let (Some((Some(a2), oa)), Some((Some(b2), ob))) = (self.lin(l), self.lin(r)) {
                    if a2 != b2 {
                        let dd = ob - oa;
                        match *op {
                            "<" => {
                                facts.rpos.push((a2, b2, dd - 1));
                                facts.rneg.push((b2, a2, -dd));
                            }
                            "<=" => {
                                facts.rpos.push((a2, b2, dd));
                                facts.rneg.push((b2, a2, -dd - 1));
                            }
                            ">" => {
                                facts.rpos.push((b2, a2, -dd - 1));
                                facts.rneg.push((a2, b2, dd));
                            }
                            ">=" => {
                                facts.rpos.push((b2, a2, -dd));
                                facts.rneg.push((a2, b2, dd - 1));
                            }
                            "==" => {
                                facts.rpos.push((a2, b2, dd));
                                facts.rpos.push((b2, a2, -dd));
                            }
                            _ => {
                                facts.rneg.push((a2, b2, dd));
                                facts.rneg.push((b2, a2, -dd));
                            }
                        }
                    }
                }
                // решение (для контрактов)
                let mut dec = None;
                if let (Ty::Int(al, ah), Ty::Int(bl, bh)) = (&a.ty, &b.ty) {
                    dec = self.decide(op, l, r, (*al, *ah), (*bl, *bh));
                }
                if dec.is_none() {
                    if let Some((i, x, rel)) = self.bound_rel(op, l, r) {
                        if self.bound_holds(i, x) {
                            if rel == "<" {
                                dec = Some(true);
                            } else if rel == ">=" {
                                dec = Some(false);
                            }
                        }
                    }
                    if let (Some(x), Some(y)) = (self.len_root(l), self.len_root(r)) {
                        if self.f.ranges.e[x].contains(&y) {
                            dec = match *op {
                                "==" => Some(true),
                                "!=" => Some(false),
                                _ => None,
                            };
                        }
                    }
                }
                self.f.last_decision = dec;
                Ok((v, facts))
            }
            EK::Binary(op @ ("&&" | "||"), l, r) => {
                let and = *op == "&&";
                let (lv, lf) = self.cond(l)?;
                let lend = self.f.cur;
                let rhs = self.new_block("rhs");
                let merge = self.new_block("sc");
                if and {
                    self.cbr(&lv.op, rhs, merge);
                } else {
                    self.cbr(&lv.op, merge, rhs);
                }
                self.set_cur(rhs);
                let snap = self.f.ranges.clone();
                if and {
                    self.apply_pos(&lf);
                } else {
                    self.apply_neg(&lf);
                }
                let (rv, rf) = self.cond(r)?;
                self.f.ranges = snap;
                let rend = self.f.cur;
                self.br(merge);
                self.set_cur(merge);
                let t = self.tmp();
                self.push(tir::Inst::Phi { dst: t.clone(), ty: LTy::I(1), inc: vec![(Opd::Bool(!and), lend), (rv.op.clone(), rend)] });
                let facts = if and {
                    Facts { pos: lf.pos.into_iter().chain(rf.pos).collect(), neg: vec![], bpos: lf.bpos.into_iter().chain(rf.bpos).collect(), bneg: vec![], epos: lf.epos.into_iter().chain(rf.epos).collect(), eneg: vec![], rpos: lf.rpos.into_iter().chain(rf.rpos).collect(), rneg: vec![] }
                } else {
                    Facts { pos: vec![], neg: lf.neg.into_iter().chain(rf.neg).collect(), bpos: vec![], bneg: lf.bneg.into_iter().chain(rf.bneg).collect(), epos: vec![], eneg: lf.eneg.into_iter().chain(rf.eneg).collect(), rpos: vec![], rneg: lf.rneg.into_iter().chain(rf.rneg).collect() }
                };
                Ok((V::plain(t, Ty::Bool), facts))
            }
            EK::Unary("!", x) => {
                let (v, f) = self.cond(x)?;
                if v.ty != Ty::Bool {
                    return err(pos, format!("cannot apply `!` to `{}`", v.ty.name()));
                }
                let t = self.bin(BinOp::Xor, Flags::NONE, 1, v.op.clone(), Opd::Bool(true));
                Ok((V::plain(t, Ty::Bool), Facts { pos: f.neg, neg: f.pos, bpos: f.bneg, bneg: f.bpos, epos: f.eneg, eneg: f.epos, rpos: f.rneg, rneg: f.rpos }))
            }
            _ => {
                let v = self.expr(e, Some(&Ty::Bool))?;
                if v.ty == Ty::Never {
                    return Ok((V::plain(Opd::Bool(false), Ty::Bool), Facts::none()));
                }
                if v.ty != Ty::Bool {
                    return err(pos, format!("condition must be `bool`, found `{}`\n= label: this is `{}`\n= help: compare explicitly, e.g. `x != 0`", v.ty.name(), v.ty.name()));
                }
                Ok((v, Facts::none()))
            }
        }
    }
}
