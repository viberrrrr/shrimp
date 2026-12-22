//! Управляющие конструкции: `if`, `while`, `loop`, `for` и слияние состояний диапазонов
//! на стыках веток.

use crate::prelude::*;

impl Compiler {
    /// Сливает состояния диапазонов нескольких веток: интервал — объединение, факты — пересечение.
    pub(crate) fn merge_states(&mut self, states: Vec<Rs>, base: Rs) {
        let nv = self.f.vars.len();
        if states.is_empty() {
            self.f.ranges = base;
            self.f.ranges.resize(nv);
            return;
        }
        let n = base.len();
        let mut m = states[0].clone();
        m.r.truncate(n);
        m.b.truncate(n);
        m.m.truncate(n);
        m.e.truncate(n);
        m.d.truncate(n);
        for s in &states[1..] {
            for i in 0..n {
                m.r[i] = match (m.r[i], s.r[i]) {
                    (Some(a), Some(b)) => Some(hull(a, b)),
                    _ => None,
                };
                let other = s.b[i].clone();
                m.b[i].retain(|x| other.contains(x));
                let oe = s.e[i].clone();
                m.e[i].retain(|x| oe.contains(x));
                let od = s.d[i].clone();
                let mut nd = vec![];
                for &(j, c) in &m.d[i] {
                    if let Some(&(_, c2)) = od.iter().find(|e| e.0 == j) {
                        nd.push((j, c.max(c2)));
                    }
                }
                m.d[i] = nd;
                m.m[i] = m.m[i] || s.m[i];
            }
        }
        m.resize(nv);
        self.f.ranges = m;
    }

    /// Объединение значений из нескольких ветвей (phi / слот в памяти).
    pub(crate) fn join(&mut self, arms: Vec<(usize, V)>) -> R<V> {
        if arms.is_empty() {
            return Ok(V::never());
        }
        if arms.len() == 1 {
            return Ok(arms.into_iter().next().unwrap().1);
        }
        let first = arms[0].1.ty.clone();
        match &first {
            Ty::Int(..) => {
                let mut h = arms[0].1.ty.range().unwrap();
                let mut w = 0;
                for (_, v) in &arms {
                    match v.ty.range() {
                        Some(r) => {
                            h = hull(h, r);
                            w = w.max(v.bits);
                        }
                        None => return Err(format!("error: branches have different types: `{}` and `{}`", first.name(), v.ty.name())),
                    }
                }
                let w = w.max(fit(h.0, h.1));
                let mut inc = vec![];
                for (blk, v) in &arms {
                    let o = self.int_conv_at(Some(*blk), v, w);
                    inc.push((o, *blk));
                }
                let t = self.tmp();
                self.push(tir::Inst::Phi { dst: t.clone(), ty: LTy::I(w), inc });
                Ok(V::int(t, h, w))
            }
            Ty::Unit => Ok(V::unit()),
            Ty::Bool | Ty::F64 | Ty::Ref(..) => {
                let l = self.lty(&first);
                let mut inc = vec![];
                for (blk, v) in &arms {
                    if v.ty != first {
                        return Err(format!("error: branches have different types: `{}` and `{}`", first.name(), v.ty.name()));
                    }
                    inc.push((self.opnd(v), *blk));
                }
                let t = self.tmp();
                self.push(tir::Inst::Phi { dst: t.clone(), ty: l, inc });
                Ok(V::plain(t, first))
            }
            _ => {
                let slot = self.alloca(&first);
                let (sz, _) = self.size_align(&first);
                for (blk, v) in &arms {
                    if v.ty != first {
                        return Err(format!("error: branches have different types: `{}` and `{}`", first.name(), v.ty.name()));
                    }
                    let args = vec![
                        Arg::new(LTy::Ptr, slot.clone()),
                        Arg::new(LTy::Ptr, v.op.clone()),
                        Arg::new(LTy::I(64), Opd::Int(sz as i128)),
                        Arg::new(LTy::I(1), Opd::Bool(false)),
                    ];
                    self.push_at(Some(*blk), tir::Inst::Call { dst: None, ret: LTy::Void, callee: Callee::Intr(Intr::Memcpy), args, fast: false });
                }
                Ok(V::plain(slot, first))
            }
        }
    }

    /// `if`/`else`: сужает диапазоны в ветках по условию и сливает результаты.
    pub(crate) fn if_expr(&mut self, c: &Expr, t: &Block, el: Option<&Expr>, expect: Option<&Ty>, pos: Pos) -> R<V> {
        let (cv, facts) = self.cond(c)?;
        let tb = self.new_block("then");
        let eb = self.new_block("else");
        let mb = self.new_block("endif");
        self.cbr(&cv.op, tb, eb);
        let snap = self.f.ranges.clone();
        let mut states = vec![];
        let mut arms = vec![];
        self.set_cur(tb);
        self.apply_pos(&facts);
        let mut vt = self.block(t, if el.is_some() { expect } else { None })?;
        if vt.ty != Ty::Never {
            if el.is_none() {
                vt = V::unit();
            }
            let tend = self.f.cur;
            self.br(mb);
            states.push(self.f.ranges.clone());
            arms.push((tend, vt));
        }
        self.f.ranges = snap.clone();
        self.set_cur(eb);
        self.apply_neg(&facts);
        let ve = match el {
            Some(e) => self.expr(e, expect)?,
            None => V::unit(),
        };
        if ve.ty != Ty::Never {
            let eend = self.f.cur;
            self.br(mb);
            states.push(self.f.ranges.clone());
            arms.push((eend, ve));
        }
        self.merge_states(states, snap);
        self.set_cur(mb);
        let _ = pos;
        self.join(arms)
    }

    /// Забывает диапазоны переменных, меняющихся в цикле: после итерации они неизвестны.
    pub(crate) fn havoc(&mut self, names: &HashSet<String>) {
        for n in names {
            if let Some(id) = self.lookup(n) {
                if self.f.ranges[id].is_some() {
                    let r = self.f.vars[id].ty.range();
                    self.f.ranges[id] = r;
                }
                self.f.ranges.b[id].clear();
                self.f.ranges.forget_len(id);
            }
        }
    }

    /// `while`: тело компилируется с забыванием изменяемых переменных; после цикла известно отрицание условия.
    pub(crate) fn while_expr(&mut self, c: &Expr, body: &Block, _pos: Pos) -> R<V> {
        let mut names = HashSet::new();
        assigned_in(c, &mut names);
        assigned_in_block(body, &mut names);
        self.havoc(&names);
        let head = self.new_block("while");
        let bb = self.new_block("body");
        let exit = self.new_block("wend");
        self.br(head);
        self.set_cur(head);
        let (cv, facts) = self.cond(c)?;
        self.cbr(&cv.op, bb, exit);
        let snap = self.f.ranges.clone();
        self.set_cur(bb);
        self.apply_pos(&facts);
        let depth = self.f.scopes.len();
        self.f.loops.push(LoopCtx { brk: exit, cont: head, broke: false, depth });
        let v = self.block(body, None)?;
        let ctx = self.f.loops.pop().unwrap();
        if v.ty != Ty::Never {
            self.br(head);
        }
        self.f.ranges = snap;
        if !ctx.broke {
            self.apply_neg(&facts);
        }
        self.set_cur(exit);
        Ok(V::unit())
    }

    /// `loop`: бесконечный цикл; выход только через `break`.
    pub(crate) fn loop_expr(&mut self, body: &Block) -> R<V> {
        let mut names = HashSet::new();
        assigned_in_block(body, &mut names);
        self.havoc(&names);
        let head = self.new_block("loop");
        let exit = self.new_block("lend");
        self.br(head);
        self.set_cur(head);
        let snap = self.f.ranges.clone();
        let depth = self.f.scopes.len();
        self.f.loops.push(LoopCtx { brk: exit, cont: head, broke: false, depth });
        let v = self.block(body, None)?;
        let ctx = self.f.loops.pop().unwrap();
        if v.ty != Ty::Never {
            self.br(head);
        }
        self.f.ranges = snap;
        self.set_cur(exit);
        Ok(if ctx.broke { V::unit() } else { V::never() })
    }

    /// `for i in lo..hi`: переменная цикла получает диапазон `[lo, hi-1]`, поэтому индексация `a[i]` обычно доказывается.
    pub(crate) fn for_expr(&mut self, var: &str, lo: &Expr, hi: &Expr, incl: bool, body: &Block, pos: Pos) -> R<V> {
        let lv = self.expr(lo, None)?;
        let hv = self.expr(hi, None)?;
        let (rl, rh) = match (lv.ty.range(), hv.ty.range()) {
            (Some(a), Some(b)) => (a, b),
            _ => return err(pos, "`for` range bounds must be integers"),
        };
        let top = if incl { rh.1 } else { rh.1 - 1 };
        let vr = (rl.0, top.max(rl.0));
        let endmax = if incl { rh.1 + 1 } else { rh.1 };
        let cr = (rl.0.min(rh.0), rl.1.max(endmax));
        let w = fit(cr.0, cr.1);
        let sg = cr.0 < 0;
        let ct = Ty::Int(cr.0, cr.1);
        let slot = self.alloca(&ct);
        let init = self.int_conv(&lv, w);
        self.store(LTy::I(w), init, &slot);
        let mut endop = self.int_conv(&hv, w);
        if incl {
            if let Some(c) = hv.is_const() {
                endop = Opd::Int(c + 1);
            } else {
                endop = self.bin(BinOp::Add, Flags::NSW, w, endop, Opd::Int(1));
            }
        }
        let mut names = HashSet::new();
        assigned_in_block(body, &mut names);
        self.havoc(&names);
        let head = self.new_block("for");
        let bb = self.new_block("body");
        let next = self.new_block("next");
        let exit = self.new_block("fend");
        self.br(head);
        self.set_cur(head);
        let i = self.load(LTy::I(w), &slot);
        let c = self.icmp(if sg { IPred::Slt } else { IPred::Ult }, w, i.clone(), endop);
        self.cbr(&c, bb, exit);
        let snap = self.f.ranges.clone();
        self.set_cur(bb);
        self.push_scope();
        let v = V { op: i.clone(), ty: Ty::Int(vr.0, vr.1), bits: w, sg, lit: false };
        let vid = self.add_var(var, Kind::Ssa(v), Ty::Int(vr.0, vr.1), false, Some(vr));
        if !incl && rl.0 >= 0 {
            let mut root = self.len_root(hi);
            if root.is_none() {
                if let (Some((hn, xn)), EK::Path(p)) = (self.f.par_hi.clone(), &hi.k) {
                    if p.len() == 1 && p[0] == hn {
                        root = self.lookup(&xn);
                    }
                }
            }
            if let Some(root) = root {
                self.f.ranges.b[vid].push(root); // i < len(x) внутри тела
            }
        }
        let depth = self.f.scopes.len();
        self.f.loops.push(LoopCtx { brk: exit, cont: next, broke: false, depth });
        let bv = self.block(body, None)?;
        self.f.loops.pop();
        self.pop_scope();
        if bv.ty != Ty::Never {
            self.br(next);
        }
        self.set_cur(next);
        let fl = if w >= 128 || !subset(cr, bits_full(w, true)) { Flags { nuw: cr.0 >= 0, nsw: false } } else { Flags { nuw: cr.0 >= 0, nsw: true } };
        let n = self.bin(BinOp::Add, fl, w, i, Opd::Int(1));
        self.store(LTy::I(w), n, &slot);
        self.br(head);
        self.f.ranges = snap;
        self.set_cur(exit);
        Ok(V::unit())
    }
}
