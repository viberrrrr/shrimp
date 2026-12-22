//! `Vec<T>`: конструкторы, перемещение владения, присваивание и запись полей вектора.

use crate::prelude::*;

impl Compiler {
    /// Перемещение `Vec`: помечает источник перемещённым, сбрасывает drop-флаг; нельзя внутри цикла для внешней переменной.
    pub fn move_vec(&mut self, id: usize, ptr: Opd, pos: Pos) -> R<V> {
        let name = self.f.vars[id].name.clone();
        if self.f.ranges.m[id] {
            return err(pos, format!("use of moved value `{}`\n= label: `{}` used here after being moved{}\n= help: Vec is not Copy; lend it with `&{}` / `&mut {}` instead of moving it", name, name, self.moved_note(id), name, name));
        }
        if let Some(l) = self.f.loops.last() {
            if self.f.vars[id].depth < l.depth {
                return err(pos, format!("cannot move `{}` inside a loop: it is declared outside of it\n= label: moved here on every iteration\n= help: lend it with `&{}` or `&mut {}`, or create the Vec inside the loop body", name, name, name));
            }
        }
        self.f.ranges.m[id] = true;
        self.f.moved_at.insert(id, pos);
        self.f.ranges.forget_len(id);
        if let Some(fl) = self.f.vec_flags.get(&id).cloned() {
            self.store(LTy::I(1), Opd::Bool(false), &fl);
        }
        Ok(V::plain(ptr, self.f.vars[id].ty.clone()))
    }

    /// Присваивание `Vec`: освобождает старый буфер и перемещает новый.
    pub(crate) fn assign_vec(&mut self, id: usize, ptr: Opd, plain: bool, rhs: &Expr, pos: Pos) -> R<V> {
        if !plain {
            return err(pos, "compound assignment is not defined for Vec");
        }
        if !self.f.vars[id].mutable {
            return err(pos, "cannot assign to an immutable variable\n= label: this variable is not mutable\n= fix: declare the variable with `let mut`");
        }
        let ty = self.f.vars[id].ty.clone();
        let v = self.expr(rhs, Some(&ty))?;
        if v.ty == Ty::Never {
            return Ok(v);
        }
        let v = self.coerce(v, &ty, "assignment", pos)?;
        self.drop_vec(id); // старый буфер (если он ещё жив)
        self.memcpy(&ptr, &v.op, &ty, true);
        if let Some(fl) = self.f.vec_flags.get(&id).cloned() {
            self.store(LTy::I(1), Opd::Bool(true), &fl);
        }
        self.f.ranges.m[id] = false;
        self.f.ranges.forget_len(id);
        Ok(V::unit())
    }

    /// `Vec::new()` и `Vec::with_len(n, x)`: выделение и инициализация буфера.
    pub(crate) fn vec_ctor(&mut self, name: &str, targs: &[TypeExpr], args: &[Expr], expect: Option<&Ty>, pos: Pos) -> R<V> {
        let fb = self.f.bind.clone();
        let exp_e = match expect {
            Some(Ty::Vec(e)) => Some((**e).clone()),
            _ => None,
        };
        match name {
            "new" => {
                if !args.is_empty() {
                    return err(pos, "Vec::new takes no arguments");
                }
                let et = if let Some(t) = targs.first() {
                    self.resolve(t, &fb, false)?
                } else if let Some(e) = exp_e {
                    e
                } else {
                    return err(pos, "cannot infer the element type: write `let v: Vec<T> = Vec::new();`");
                };
                if has_heap(&et) {
                    return err(pos, "Vec elements cannot be Vec, slices or references");
                }
                let vty = Ty::Vec(Box::new(et.clone()));
                let slot = self.alloca(&vty);
                let (_, al) = self.size_align(&et);
                self.vec_store(&slot, 0, Opd::IntToPtr(al.max(1)), LTy::Ptr);
                self.vec_store(&slot, 1, Opd::Int(0), LTy::I(64));
                self.vec_store(&slot, 2, Opd::Int(0), LTy::I(64));
                Ok(V::plain(slot, vty))
            }
            "with_len" => {
                if args.len() != 2 {
                    return err(pos, "Vec::with_len takes (length, initial value)");
                }
                let nv = self.expr(&args[0], None)?;
                let nv = self.coerce(nv, &Ty::Int(0, 1 << 40), "length", pos)?;
                let iv = self.expr(&args[1], exp_e.as_ref())?;
                if iv.ty == Ty::Never {
                    return Ok(iv);
                }
                let et = match exp_e {
                    Some(t) => t,
                    None => match &iv.ty {
                        Ty::Int(l, h) => canon32(*l, *h).map_err(|m| format!("{}:{}: error: {}", pos.line, pos.col, m))?,
                        t => t.clone(),
                    },
                };
                if has_heap(&et) {
                    return err(pos, "Vec elements cannot be Vec, slices or references");
                }
                let iv = self.coerce(iv, &et, "initial value", pos)?;
                let vty = Ty::Vec(Box::new(et.clone()));
                let slot = self.alloca(&vty);
                let (sz, al) = self.size_align(&et);
                let n = self.opnd(&nv);
                let bytes = self.bin(BinOp::Mul, Flags::NUW, 64, n.clone(), Opd::Int(sz as i128));
                let p = self.icall(LTy::Ptr, Callee::Rt(Rt::Alloc), vec![Arg::new(LTy::I(64), bytes.clone()), Arg::new(LTy::I(64), Opd::Int(al.max(1) as i128))]);
                self.vec_store(&slot, 0, p.clone(), LTy::Ptr);
                self.vec_store(&slot, 1, n.clone(), LTy::I(64));
                self.vec_store(&slot, 2, n.clone(), LTy::I(64));
                let is_zero = match &iv.ty {
                    Ty::Int(..) => iv.is_const() == Some(0),
                    Ty::F64 => iv.op == Opd::Float(0f64.to_bits()),
                    Ty::Bool => iv.op == Opd::Bool(false),
                    _ => false,
                };
                if is_zero {
                    let args = vec![Arg::new(LTy::Ptr, p.clone()), Arg::new(LTy::I(8), Opd::Int(0)), Arg::new(LTy::I(64), bytes.clone()), Arg::new(LTy::I(1), Opd::Bool(false))];
                    self.icall(LTy::Void, Callee::Intr(Intr::Memset), args);
                } else {
                    let ctr = self.alloca(&Ty::Int(0, 1 << 40));
                    self.store(LTy::I(64), Opd::Int(0), &ctr);
                    let (head, body, exit) = (self.new_block("vfill"), self.new_block("vfillb"), self.new_block("vfille"));
                    self.br(head);
                    self.set_cur(head);
                    let i = self.load(LTy::I(64), &ctr);
                    let c = self.icmp(IPred::Ult, 64, i.clone(), n.clone());
                    self.cbr(&c, body, exit);
                    self.set_cur(body);
                    let el = self.lty(&et);
                    let ep = self.gep(el, &p, vec![(64, i.clone())]);
                    self.store_val(&ep, &iv, &et);
                    let n2 = self.bin(BinOp::Add, Flags::NUW, 64, i, Opd::Int(1));
                    self.store(LTy::I(64), n2, &ctr);
                    self.br(head);
                    self.set_cur(exit);
                }
                Ok(V::plain(slot, vty))
            }
            _ => err(pos, format!("Vec has no function `{}` (available: new, with_len)", name)),
        }
    }

    /// Записывает поле заголовка `Vec` (указатель / длина / ёмкость).
    pub(crate) fn vec_store(&mut self, slot: &Opd, k: u32, val: Opd, lt: LTy) {
        let p = self.field_ptr(LTy::VecHdr, slot, k);
        self.store(lt, val, &p);
    }
}
