//! Диспетчер выражений: `expr` раскладывает узел AST по специализированным обработчикам.

use crate::prelude::*;

impl Compiler {
    /// Главный диспетчер: вычисляет выражение и возвращает значение `V`. `expect` — ожидаемый тип (для литералов и вывода generic).
    pub fn expr(&mut self, e: &Expr, expect: Option<&Ty>) -> R<V> {
        let pos = e.pos;
        match &e.k {
            EK::Int(v) => Ok(V::konst(*v)),
            EK::Float(f) => Ok(V::plain(Opd::Float(f.to_bits()), Ty::F64)),
            EK::Bool(b) => Ok(V::plain(Opd::Bool(*b), Ty::Bool)),
            EK::Unit => Ok(V::unit()),
            EK::Str(_) => err(pos, "string literals may only be used as arguments of print/println"),
            EK::Path(p) => self.path_expr(p, expect, pos),
            EK::Unary(op, x) => {
                let v = self.expr(x, expect)?;
                if v.ty == Ty::Never {
                    return Ok(v);
                }
                match (*op, &v.ty) {
                    ("-", Ty::Int(..)) => self.arith_int("-", V::konst(0), v, pos),
                    ("-", Ty::F64) => {
                        let t = self.tmp();
                        let fast = self.f.fast;
                        self.push(tir::Inst::FNeg { dst: t.clone(), fast, a: v.op.clone() });
                        Ok(V::plain(t, Ty::F64))
                    }
                    ("!", Ty::Bool) => {
                        let t = self.bin(BinOp::Xor, Flags::NONE, 1, v.op.clone(), Opd::Bool(true));
                        Ok(V::plain(t, Ty::Bool))
                    }
                    _ => err(pos, format!("cannot apply `{}` to `{}`", op, v.ty.name())),
                }
            }
            EK::Binary(op, l, r) => match *op {
                "&&" | "||" | "==" | "!=" | "<" | "<=" | ">" | ">=" => Ok(self.cond(e)?.0),
                _ => {
                    let a = self.expr(l, None)?;
                    let b = self.expr(r, None)?;
                    self.binop(op, a, b, pos)
                }
            },
            EK::Assign(op, l, r) => {
                if let EK::Path(pp) = &l.k {
                    if pp.len() == 1 {
                        if let Some(id) = self.lookup(&pp[0]) {
                            if let (Kind::Mem(ptr), Ty::Vec(_)) = (self.f.vars[id].kind.clone(), self.f.vars[id].ty.clone()) {
                                return self.assign_vec(id, ptr, op.is_none(), r, pos);
                            }
                        }
                    }
                }
                // `v[i] = f(&mut v)`: вызов справа может перевыделить буфер `Vec`, и адрес слева устареет
                if !matches!(l.k, EK::Path(_)) {
                    if let Some(rn) = root_name(l) {
                        let is_vec = self.lookup(&rn).map_or(false, |id| matches!(self.f.vars[id].ty, Ty::Vec(_)));
                        if is_vec && may_mutate(r, &rn) {
                            return err(pos, format!("aliasing violation: `{}` is modified while the assignment target inside it is being computed\n= label: the right-hand side may reallocate `{}`, and the address on the left would dangle\n= fix: evaluate the right-hand side first: `let x = ...; {}[..] = x;`", rn, rn, rn));
                        }
                    }
                }
                let p = self.place(l)?;
                if !p.mutable {
                    return err(pos, "cannot assign to an immutable place\n= label: this place is not mutable\n= fix: declare the variable with `let mut`");
                }
                let v = match op {
                    None => self.expr(r, Some(&p.ty))?,
                    Some(o) => {
                        let cur = self.load_place(&p);
                        let rhs = self.expr(r, None)?;
                        self.binop(o, cur, rhs, pos)?
                    }
                };
                if v.ty == Ty::Never {
                    return Ok(v);
                }
                let v2 = self.coerce(v, &p.ty, "assignment", pos)?;
                self.store_val(&p.ptr, &v2, &p.ty);
                if let Some(id) = p.var {
                    if self.f.ranges[id].is_some() {
                        self.f.ranges[id] = v2.ty.range();
                    }
                    self.f.ranges.b[id].clear();
                    self.f.ranges.forget_rel(id);
                }
                Ok(V::unit())
            }
            EK::Call(path, targs, args) => self.call(path, targs, args, expect, pos),
            EK::Field(..) | EK::Index(..) | EK::Deref(..) => {
                let p = self.place(e)?;
                if matches!(p.ty, Ty::Vec(_) | Ty::Slice(_)) {
                    return err(pos, "cannot move a Vec out of a reference or use a slice as a value (pass `&v` / `&mut v`)");
                }
                Ok(self.load_place(&p))
            }
            EK::Slice(..) => err(pos, "a sub-slice must be passed directly as a call argument: `f(&a[lo..hi])`"),
            EK::AddrOf(..) => err(pos, "references are second-class: `&`/`&mut` may only appear directly as call arguments"),
            EK::StructLit(name, targs, fields) => self.struct_lit(name, targs, fields, expect, pos),
            EK::ArrayLit(items) => self.array_lit(items, expect, pos),
            EK::ArrayRepeat(v, n) => self.array_repeat(v, n, expect, pos),
            EK::If(c, t, el) => self.if_expr(c, t, el.as_deref(), expect, pos),
            EK::Match(s, arms) => self.match_expr(s, arms, expect, pos),
            EK::Block(b) => self.block(b, expect),
            EK::While(c, b) => self.while_expr(c, b, pos),
            EK::Loop(b) => self.loop_expr(b),
            EK::For(var, lo, hi, incl, body) => self.for_expr(var, lo, hi, *incl, body, pos),
            EK::ParFor(var, lo, hi, body) => self.par_for(var, lo, hi, body, pos),
            EK::Break => {
                let (t, d) = match self.f.loops.last_mut() {
                    Some(l) => {
                        l.broke = true;
                        (l.brk, l.depth)
                    }
                    None => return err(pos, "`break` outside of a loop\n= label: not inside `while`, `loop` or `for`"),
                };
                self.drop_scopes(d);
                self.br(t);
                Ok(V::never())
            }
            EK::Continue => {
                let (t, d) = match self.f.loops.last() {
                    Some(l) => (l.cont, l.depth),
                    None => return err(pos, "`continue` outside of a loop"),
                };
                self.drop_scopes(d);
                self.br(t);
                Ok(V::never())
            }
            EK::Return(v) => {
                let ret = self.f.ret.clone();
                let val = match v {
                    Some(x) => self.expr(x, Some(&ret))?,
                    None => V::unit(),
                };
                if val.ty != Ty::Never {
                    self.f.tail_lin = match v {
                        Some(x) => self.lin(x),
                        None => None,
                    };
                    self.emit_return(val, pos)?;
                }
                Ok(V::never())
            }
            EK::Cast(x, te) => {
                let bind = self.f.bind.clone();
                let to = self.resolve(te, &bind, false)?;
                let v = self.expr(x, None)?;
                self.cast(v, &to, pos)
            }
        }
    }

    /// Имя или путь: переменная, константа, статический массив, вариант enum без аргументов.
    pub(crate) fn path_expr(&mut self, p: &[String], expect: Option<&Ty>, pos: Pos) -> R<V> {
        if p.len() == 2 {
            return self.enum_ctor(&p[0], &p[1], &[], &[], expect, pos);
        }
        if p.len() != 1 {
            return err(pos, "invalid path");
        }
        let n = &p[0];
        if let Some(id) = self.lookup(n) {
            let var = self.f.vars[id].clone();
            return match var.kind {
                Kind::Ssa(v) => {
                    let mut v = v;
                    if let (Ty::Int(..), Some(r)) = (&v.ty, self.f.ranges[id]) {
                        if r.0 == r.1 {
                            let (dl, dh) = var.ty.range().unwrap_or(r);
                            return Ok(V { op: Opd::Int(r.0), ty: Ty::Int(r.0, r.1), bits: fit(dl, dh), sg: dl < 0, lit: false });
                        }
                        v.ty = Ty::Int(r.0, r.1);
                    }
                    Ok(v)
                }
                Kind::Mem(ptr) => {
                    if let Ty::Vec(_) = var.ty {
                        return self.move_vec(id, ptr, pos);
                    }
                    let pl = Place { ptr, ty: var.ty, mutable: var.mutable, root: Some(id), path: vec![], var: Some(id) };
                    Ok(self.load_place(&pl))
                }
                Kind::Alias(ptr, m) => Ok(V::plain(ptr, Ty::Ref(Box::new(var.ty), m))),
            };
        }
        if let Some(Ty::Const(c)) = self.f.bind.get(n) {
            return Ok(V::konst(*c));
        }
        if let Some(k) = self.consts.get(n).cloned() {
            let bind = self.f.bind.clone();
            let t = self.resolve(&k.ty, &bind, false)?;
            return match t {
                Ty::F64 => {
                    let f = self.ceval_f(&k.val)?;
                    Ok(V::plain(Opd::Float(f.to_bits()), Ty::F64))
                }
                Ty::Bool => {
                    let c = self.ceval(&k.val, &Bind::new())?;
                    Ok(V::plain(Opd::Bool(c != 0), Ty::Bool))
                }
                _ => {
                    let c = self.ceval(&k.val, &Bind::new())?;
                    Ok(V::konst(c))
                }
            };
        }
        if self.statics.iter().any(|s| &s.name == n) {
            return err(pos, format!("static `{}` can only be used inside `main` (pass it by reference to other functions)", n));
        }
        err(pos, format!("unknown name `{}`\n= label: not found in this scope", n))
    }
}
