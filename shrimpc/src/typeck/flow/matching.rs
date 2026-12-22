//! `match`: паттерны, проверка исчерпываемости и привязки.

use crate::prelude::*;

impl Compiler {
    /// `match`: проверка исчерпываемости, паттерны (литералы, диапазоны, варианты, кортежи, привязки) и слияние ветвей.
    pub(crate) fn match_expr(&mut self, s: &Expr, arms: &[Arm], expect: Option<&Ty>, pos: Pos) -> R<V> {
        let sv = self.expr(s, None)?;
        if sv.ty == Ty::Never {
            return Ok(sv);
        }
        let svar = self.var_of(s);
        let snap = self.f.ranges.clone();
        let merge = self.new_block("mend");
        let mut results: Vec<(usize, V)> = vec![];
        let mut states = vec![];
        let arm_blocks: Vec<usize> = arms.iter().map(|_| self.new_block("arm")).collect();
        match sv.ty.clone() {
            Ty::Adt(..) => {
                let (ll, variants) = match &self.adts[&sv.ty] {
                    AdtInfo { kind: AdtKind::Enum(v), ll, .. } => (ll.clone(), v.clone()),
                    _ => return err(pos, "cannot match on a struct"),
                };
                let tagp = self.field_ptr(ll.clone(), &sv.op, 0);
                let tag = self.load(LTy::I(32), &tagp);
                let mut cases: Vec<(usize, usize)> = vec![];
                let mut default: Option<usize> = None;
                for (ai, arm) in arms.iter().enumerate() {
                    match &arm.pat {
                        Pat::Variant(en, vn, subs) => {
                            let ename = if let Ty::Adt(n, _) = &sv.ty { n.clone() } else { String::new() };
                            if *en != ename {
                                return err(arm.pos, format!("pattern of enum `{}` used on `{}`", en, sv.ty.name()));
                            }
                            let vi = match variants.iter().position(|(n, _)| n == vn) {
                                Some(i) => i,
                                None => return err(arm.pos, format!("enum `{}` has no variant `{}`", en, vn)),
                            };
                            if subs.len() != variants[vi].1.len() {
                                return err(arm.pos, format!("variant `{}` has {} field(s), pattern has {}", vn, variants[vi].1.len(), subs.len()));
                            }
                            if !cases.iter().any(|(v, _)| *v == vi) && default.is_none() {
                                cases.push((vi, arm_blocks[ai]));
                            }
                        }
                        Pat::Wild | Pat::Bind(_) => {
                            if default.is_none() {
                                default = Some(arm_blocks[ai]);
                            }
                        }
                        _ => return err(arm.pos, "invalid pattern for an enum"),
                    }
                }
                if default.is_none() {
                    let missing: Vec<&str> = variants.iter().enumerate().filter(|(i, _)| !cases.iter().any(|(v, _)| v == i)).map(|(_, (n, _))| n.as_str()).collect();
                    if !missing.is_empty() {
                        return err(pos, format!("non-exhaustive match: missing variant(s) {}\n= label: not covered: {}\n= fix: add the arm `{} => ...` or a `_ => ...` arm", missing.join(", "), missing.join(", "), missing[0]));
                    }
                }
                let dflt = match default {
                    Some(d) => d,
                    None => {
                        let u = self.new_block("unreach");
                        let cur = self.f.cur;
                        self.set_cur(u);
                        self.term(Term::Unreachable);
                        self.set_cur(cur);
                        u
                    }
                };
                self.term(Term::Switch { v: tag, default: dflt, cases: cases.iter().map(|(vi, b)| (*vi as i128, *b)).collect() });
                for (ai, arm) in arms.iter().enumerate() {
                    self.set_cur(arm_blocks[ai]);
                    self.f.ranges = snap.clone();
                    self.push_scope();
                    match &arm.pat {
                        Pat::Variant(_, vn, subs) => {
                            let vi = variants.iter().position(|(n, _)| n == vn).unwrap();
                            let ftys = variants[vi].1.clone();
                            let base = self.field_ptr(ll.clone(), &sv.op, 1);
                            let mut off = 0u64;
                            for (k, ft) in ftys.iter().enumerate() {
                                let (fs, fa) = self.size_align(ft);
                                off = align_up(off, fa);
                                if let Pat::Bind(name) = &subs[k] {
                                    let fp = self.gep(LTy::I(8), &base, vec![(64, Opd::Int(off as i128))]);
                                    let pl = Place { ptr: fp, ty: ft.clone(), mutable: false, root: None, path: vec![], var: None };
                                    let v = self.load_place(&pl);
                                    self.bind_value(name, v, ft.clone(), false, arm.pos)?;
                                } else if !matches!(subs[k], Pat::Wild) {
                                    return err(arm.pos, "only bindings and `_` are supported inside variant patterns");
                                }
                                off += fs;
                            }
                        }
                        Pat::Bind(name) => {
                            self.bind_value(name, sv.clone(), sv.ty.clone(), false, arm.pos)?;
                        }
                        _ => {}
                    }
                    let v = self.expr(&arm.body, expect)?;
                    self.pop_scope();
                    if v.ty != Ty::Never {
                        let e = self.f.cur;
                        self.br(merge);
                        results.push((e, v));
                        states.push(self.f.ranges.clone());
                    }
                }
            }
            Ty::Int(..) | Ty::Bool => {
                let is_bool = sv.ty == Ty::Bool;
                let srange = sv.ty.range();
                let mut covered: Vec<Rg> = vec![];
                let mut seen_t = false;
                let mut seen_f = false;
                let mut catch_all = false;
                let mut cur_test = self.f.cur;
                for (ai, arm) in arms.iter().enumerate() {
                    if catch_all {
                        break;
                    }
                    self.set_cur(cur_test);
                    match &arm.pat {
                        Pat::Wild | Pat::Bind(_) => {
                            self.br(arm_blocks[ai]);
                            catch_all = true;
                        }
                        Pat::Bool(b) if is_bool => {
                            if *b {
                                seen_t = true
                            } else {
                                seen_f = true
                            }
                            let nt = self.new_block("test");
                            let c = if *b {
                                sv.op.clone()
                            } else {
                                self.bin(BinOp::Xor, Flags::NONE, 1, sv.op.clone(), Opd::Bool(true))
                            };
                            self.cbr(&c, arm_blocks[ai], nt);
                            cur_test = nt;
                        }
                        Pat::Int(_) | Pat::IntRange(..) if !is_bool => {
                            let (a, b) = match &arm.pat {
                                Pat::Int(c) => (*c, *c),
                                Pat::IntRange(a, b) => (*a, *b),
                                _ => unreachable!(),
                            };
                            covered.push((a, b));
                            let r = srange.unwrap();
                            let mut conds = vec![];
                            if a > r.0 || a == b {
                                let cmp = if a == b { IPred::Eq } else if sv.sg { IPred::Sge } else { IPred::Uge };
                                let c = self.icmp(cmp, sv.bits, self.opnd(&sv), Opd::Int(a));
                                conds.push(c);
                            }
                            if b < r.1 && a != b {
                                let c = self.icmp(if sv.sg { IPred::Sle } else { IPred::Ule }, sv.bits, self.opnd(&sv), Opd::Int(b));
                                conds.push(c);
                            }
                            let c = match conds.len() {
                                0 => Opd::Bool(true),
                                1 => conds[0].clone(),
                                _ => self.bin(BinOp::And, Flags::NONE, 1, conds[0].clone(), conds[1].clone()),
                            };
                            let nt = self.new_block("test");
                            self.cbr(&c, arm_blocks[ai], nt);
                            cur_test = nt;
                        }
                        _ => return err(arm.pos, "pattern does not match the scrutinee type"),
                    }
                }
                if !catch_all {
                    let exhaustive = if is_bool {
                        seen_t && seen_f
                    } else {
                        let r = srange.unwrap();
                        covered.sort();
                        let mut next = r.0;
                        for (a, b) in &covered {
                            if *a <= next {
                                next = next.max(b + 1);
                            }
                        }
                        next > r.1
                    };
                    if !exhaustive {
                        return err(pos, "non-exhaustive match: add a `_` arm\n= label: the patterns do not cover every value\n= fix: add `_ => ...` as the last arm");
                    }
                    self.set_cur(cur_test);
                    self.term(Term::Unreachable);
                }
                for (ai, arm) in arms.iter().enumerate() {
                    if catch_all && ai > 0 && matches!(arms[..ai].iter().find(|a| matches!(a.pat, Pat::Wild | Pat::Bind(_))), Some(_)) {
                        // недостижимая ветка после `_`
                        self.set_cur(arm_blocks[ai]);
                        self.term(Term::Unreachable);
                        continue;
                    }
                    self.set_cur(arm_blocks[ai]);
                    self.f.ranges = snap.clone();
                    self.push_scope();
                    if let (Some(id), Pat::Int(_) | Pat::IntRange(..)) = (svar, &arm.pat) {
                        let (a, b) = match &arm.pat {
                            Pat::Int(c) => (*c, *c),
                            Pat::IntRange(a, b) => (*a, *b),
                            _ => unreachable!(),
                        };
                        self.apply(&[(id, (a, b))]);
                    }
                    if let Pat::Bind(name) = &arm.pat {
                        self.bind_value(name, sv.clone(), sv.ty.clone(), false, arm.pos)?;
                    }
                    let v = self.expr(&arm.body, expect)?;
                    self.pop_scope();
                    if v.ty != Ty::Never {
                        let e = self.f.cur;
                        self.br(merge);
                        results.push((e, v));
                        states.push(self.f.ranges.clone());
                    }
                }
            }
            t => return err(pos, format!("cannot match on `{}`", t.name())),
        }
        self.merge_states(states, snap);
        self.set_cur(merge);
        self.join(results)
    }
}
