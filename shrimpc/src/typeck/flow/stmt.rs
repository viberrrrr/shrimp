//! Блоки, `let` и привязка значений к переменным.

use crate::prelude::*;

impl Compiler {
    /// Компилирует блок: операторы и хвостовое выражение; область видимости закрывается на выходе.
    pub fn block(&mut self, b: &Block, expect: Option<&Ty>) -> R<V> {
        self.push_scope();
        let mut diverged = false;
        for s in &b.stmts {
            match s {
                Stmt::Let { name, mutable, ty, init, pos } => {
                    if self.let_stmt(name, *mutable, ty, init, *pos)? {
                        diverged = true;
                    }
                }
                Stmt::Expr(e) => {
                    let v = self.expr(e, None)?;
                    if v.ty == Ty::Never {
                        diverged = true;
                    }
                }
            }
        }
        let mut r = match &b.tail {
            Some(t) => self.expr(t, expect)?,
            None => V::unit(),
        };
        self.f.tail_lin = match &b.tail {
            Some(t) => self.lin(t),
            None => None,
        };
        if !diverged && r.ty != Ty::Never && !self.f.vec_scopes.last().unwrap().is_empty() {
            if r.ty.is_agg() {
                // значение может указывать в освобождаемую кучу: скопировать до drop
                let t = r.ty.clone();
                let tmp = self.alloca(&t);
                self.memcpy(&tmp, &r.op, &t, true);
                r = V::plain(tmp, t);
            }
            let top = self.f.vec_scopes.len() - 1;
            self.drop_scopes(top);
        }
        self.pop_scope();
        if diverged {
            return Ok(V::never());
        }
        Ok(r)
    }

    /// `let`: вычисляет инициализатор, проверяет тип и заводит переменную. Возвращает `true`, если инициализатор расходится (тип `Never`) и код после недостижим.
    pub(crate) fn let_stmt(&mut self, name: &str, mutable: bool, ty: &Option<TypeExpr>, init: &Option<Expr>, pos: Pos) -> R<bool> {
        let bind = self.f.bind.clone();
        let decl = match ty {
            Some(t) => Some(self.resolve(t, &bind, false)?),
            None => None,
        };
        match init {
            None => {
                let t = match decl {
                    Some(t) => t,
                    None => return err(pos, "`let` needs a type annotation or an initializer\n= fix: `let x: i32;` or `let x = 0;`"),
                };
                if !self.zero_ok(&t) {
                    return err(pos, "uninitialised variables are zero-initialised; this type does not contain 0");
                }
                let a = self.alloca(&t);
                let l = self.lty(&t);
                self.store(l, Opd::Zero, &a);
                let r = if t.range().is_some() { Some((0, 0)) } else { None };
                self.add_var(name, Kind::Mem(a), t, true, r);
                Ok(false)
            }
            Some(e) => {
                self.f.last_post = None;
                let v = self.expr(e, decl.as_ref())?;
                let post = if matches!(e.k, EK::Call(..)) { self.f.last_post.take() } else { None };
                self.f.last_post = None;
                if v.ty == Ty::Never {
                    return Ok(true);
                }
                if let Ty::Ref(..) = v.ty {
                    return err(pos, "references are second-class: they cannot be stored in variables, pass them directly to calls");
                }
                let target = match decl {
                    Some(t) => t,
                    None => match &v.ty {
                        Ty::Int(l, h) => {
                            if mutable {
                                canon32(*l, *h).map_err(|m| format!("{}:{}: error: {}", pos.line, pos.col, m))?
                            } else {
                                if fit(*l, *h) > 64 {
                                    return err(pos, "intermediate value does not fit into 64 bits; add a type annotation");
                                }
                                v.ty.clone()
                            }
                        }
                        o => o.clone(),
                    },
                };
                let ipos = init.as_ref().map(|e| e.pos).unwrap_or(pos);
                let v2 = self.coerce(v, &target, "initializer", ipos)?;
                self.bind_value(name, v2, target, mutable, pos)?;
                if let Some(tmp) = post {
                    if let Some(&id) = self.f.scopes.last().and_then(|sc| sc.get(name)) {
                        self.f.ranges.rename(tmp, id);
                    }
                }
                Ok(false)
            }
        }
    }

    /// Сохраняет значение в новую переменную нужного типа (SSA или память) с учётом диапазона.
    pub fn bind_value(&mut self, name: &str, v: V, target: Ty, mutable: bool, pos: Pos) -> R<()> {
        match &target {
            Ty::Int(..) | Ty::Bool | Ty::F64 => {
                if mutable {
                    let a = self.alloca(&target);
                    let l = self.lty(&target);
                    self.store(l, v.op.clone(), &a);
                    let r = v.ty.range();
                    self.add_var(name, Kind::Mem(a), target, true, r);
                } else {
                    let r = v.ty.range();
                    self.add_var(name, Kind::Ssa(v), target, false, r);
                }
            }
            Ty::Unit => {
                self.add_var(name, Kind::Ssa(V::unit()), Ty::Unit, false, None);
            }
            Ty::Array(..) | Ty::Adt(..) | Ty::Vec(..) => {
                let a = self.alloca(&target);
                self.memcpy(&a, &v.op, &target, false);
                let is_vec = matches!(target, Ty::Vec(_));
                let id = self.add_var(name, Kind::Mem(a), target, mutable, None);
                if is_vec {
                    self.register_vec(id);
                }
            }
            _ => return err(pos, "cannot bind a value of this type"),
        }
        Ok(())
    }
}
