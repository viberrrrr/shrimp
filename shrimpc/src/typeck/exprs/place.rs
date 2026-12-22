//! Места (lvalue): переменные, поля, элементы массивов и срезов; загрузка/сохранение
//! и индексация с доказательством границ (`dyn_index`).

use crate::prelude::*;

impl Compiler {
    /// Кладёт скаляр в стековый слот и возвращает его как место (нужно, когда требуется адрес).
    pub(crate) fn spill(&mut self, v: &V) -> Place {
        let a = self.alloca(&v.ty);
        let l = self.lty(&v.ty);
        self.store(l, v.op.clone(), &a);
        Place { ptr: a, ty: v.ty.clone(), mutable: false, root: None, path: vec![], var: None }
    }

    /// Место для выражения-аргумента: имя-алиас ссылки разыменовывается автоматически.
    pub(crate) fn place_auto(&mut self, e: &Expr) -> R<Place> {
        if let EK::Path(p) = &e.k {
            if p.len() == 1 {
                if let Some(id) = self.lookup(&p[0]) {
                    let var = self.f.vars[id].clone();
                    if let Kind::Alias(ptr, m) = var.kind {
                        return Ok(Place { ptr, ty: var.ty, mutable: m, root: Some(id), path: vec![], var: None });
                    }
                }
            }
        }
        self.place(e)
    }

    /// Вычисляет место (lvalue): переменная, поле, индекс, разыменование. Индексы проверяются на границы.
    pub fn place(&mut self, e: &Expr) -> R<Place> {
        match &e.k {
            EK::Path(p) if p.len() == 1 => {
                let id = match self.lookup(&p[0]) {
                    Some(i) => i,
                    None => return err(e.pos, format!("unknown variable `{}`\n= label: not found in this scope", p[0])),
                };
                let var = self.f.vars[id].clone();
                match var.kind {
                    Kind::Mem(ptr) => {
                        if matches!(var.ty, Ty::Vec(_)) && self.f.ranges.m[id] {
                            return err(e.pos, format!("use of moved value `{}`\n= label: `{}` used here after being moved{}\n= help: Vec is not Copy; lend it with `&{}` / `&mut {}` instead of moving it", p[0], p[0], self.moved_note(id), p[0], p[0]));
                        }
                        Ok(Place { ptr, ty: var.ty, mutable: var.mutable, root: Some(id), path: vec![], var: Some(id) })
                    }
                    Kind::Ssa(v) => {
                        let mut pl = self.spill(&V { ty: var.ty.clone(), ..v });
                        pl.root = Some(id);
                        Ok(pl)
                    }
                    Kind::Alias(..) => err(e.pos, format!("`{}` is a reference; use `*{}` to access the value", p[0], p[0])),
                }
            }
            EK::Deref(inner) => {
                if let EK::Path(p) = &inner.k {
                    if p.len() == 1 {
                        if let Some(id) = self.lookup(&p[0]) {
                            let var = self.f.vars[id].clone();
                            if let Kind::Alias(ptr, m) = var.kind {
                                return Ok(Place { ptr, ty: var.ty, mutable: m, root: Some(id), path: vec![], var: None });
                            }
                        }
                    }
                }
                err(e.pos, "`*` can only be applied to reference parameters")
            }
            EK::Field(base, f) => {
                let bp = self.place_auto(base)?;
                let (idx, fty, ll) = match &bp.ty {
                    Ty::Adt(..) => {
                        let info = &self.adts[&bp.ty];
                        match &info.kind {
                            AdtKind::Struct(fs) => match fs.iter().position(|(n, _)| n == f) {
                                Some(i) => (i, fs[i].1.clone(), info.ll.clone()),
                                None => return err(e.pos, format!("type `{}` has no field `{}`", bp.ty.name(), f)),
                            },
                            _ => return err(e.pos, "field access on an enum"),
                        }
                    }
                    t => return err(e.pos, format!("type `{}` has no fields", t.name())),
                };
                let t = self.field_ptr(ll, &bp.ptr, idx as u32);
                let mut path = bp.path.clone();
                path.push(f.clone());
                Ok(Place { ptr: t, ty: fty, mutable: bp.mutable, root: bp.root, path, var: None })
            }
            EK::Index(base, ie) => {
                let bp = self.place_auto(base)?;
                let bty = bp.ty.clone();
                if let Ty::Slice(et) | Ty::Vec(et) = &bty {
                    return self.dyn_index(&bp, (**et).clone(), ie, e.pos);
                }
                let (et, n) = match &bp.ty {
                    Ty::Array(et, n) => ((**et).clone(), *n),
                    t => return err(e.pos, format!("cannot index into `{}`", t.name())),
                };
                let mut iv = self.expr(ie, None)?;
                if iv.ty == Ty::Never {
                    return Ok(bp);
                }
                let r = match iv.ty.range() {
                    Some(r) => r,
                    None => return err(ie.pos, format!("array index must be an integer, found `{}`", iv.ty.name())),
                };
                if n == 0 {
                    return err(e.pos, "cannot index into an empty array");
                }
                let tr = (0, n as i128 - 1);
                if subset(r, tr) {
                    self.stats.idx_proven += 1;
                } else {
                    if inter(r, tr).is_none() {
                        return err(ie.pos, format!("index in range [{}, {}] is always out of bounds for array of length {}\n= label: index is {}, but valid indices are 0..={}\n= help: arrays are 0-indexed; the last element is [{}]", r.0, r.1, n, if r.0 == r.1 { r.0.to_string() } else { format!("[{}, {}]", r.0, r.1) }, n - 1, n - 1));
                    }
                    self.range_check(&iv, tr, 2, ie.pos)?;
                    self.stats.idx_checked += 1;
                    let ix = inter(r, tr).unwrap();
                    iv.ty = Ty::Int(ix.0, ix.1);
                    // после успешной проверки индекс-переменная сужена
                    if let EK::Path(p) = &ie.k {
                        if p.len() == 1 {
                            if let Some(id) = self.lookup(&p[0]) {
                                if self.f.ranges[id].is_some() {
                                    self.f.ranges[id] = Some(ix);
                                }
                            }
                        }
                    }
                }
                let idx64 = self.int_conv(&iv, 64);
                let al = self.lty(&bp.ty);
                let t = self.gep(al, &bp.ptr, vec![(64, Opd::Int(0)), (64, idx64)]);
                let mut path = bp.path.clone();
                path.push("[]".into());
                Ok(Place { ptr: t, ty: et, mutable: bp.mutable, root: bp.root, path, var: None })
            }
            _ => {
                let v = self.expr(e, None)?;
                if v.ty.is_agg() {
                    Ok(Place { ptr: v.op, ty: v.ty, mutable: false, root: None, path: vec![], var: None })
                } else {
                    Ok(self.spill(&v))
                }
            }
        }
    }

    /// Загружает значение из места (агрегаты остаются указателями).
    pub fn load_place(&mut self, p: &Place) -> V {
        match &p.ty {
            Ty::Int(l, h) => {
                let bits = fit(*l, *h);
                let mut r = (*l, *h);
                if let Some(id) = p.var {
                    if let Some(c) = self.f.ranges[id] {
                        r = c;
                    }
                }
                if r.0 == r.1 {
                    return V { op: Opd::Int(r.0), ty: Ty::Int(r.0, r.1), bits, sg: *l < 0, lit: false };
                }
                let t = self.load(LTy::I(bits), &p.ptr);
                V { op: t, ty: Ty::Int(r.0, r.1), bits, sg: *l < 0, lit: false }
            }
            Ty::Bool => {
                let t = self.load(LTy::I(1), &p.ptr);
                V::plain(t, Ty::Bool)
            }
            Ty::F64 => {
                let t = self.load(LTy::F64, &p.ptr);
                V::plain(t, Ty::F64)
            }
            Ty::Unit => V::unit(),
            t => V::plain(p.ptr.clone(), t.clone()),
        }
    }

    /// Записывает значение по указателю: скаляры `store`, агрегаты `memcpy`.
    pub fn store_val(&mut self, ptr: &Opd, v: &V, t: &Ty) {
        match t {
            Ty::Int(..) | Ty::Bool | Ty::F64 => {
                let l = self.lty(t);
                self.store(l, v.op.clone(), ptr);
            }
            Ty::Array(..) | Ty::Adt(..) | Ty::Vec(..) => self.memcpy(ptr, &v.op, t, true),
            _ => {}
        }
    }

    /// Индексация с непостоянным индексом: доказывает границы по диапазону индекса и фактам `i < len(x)`, иначе ставит проверку.
    pub(crate) fn dyn_index(&mut self, bp: &Place, et: Ty, ie: &Expr, pos: Pos) -> R<Place> {
        let (ptr, len) = match &bp.ty {
            Ty::Slice(_) => {
                bp.ptr.fat()
            }
            _ => (self.vec_field(&bp.ptr, 0), self.vec_field(&bp.ptr, 1)),
        };
        let iv = self.expr(ie, None)?;
        if iv.ty == Ty::Never {
            return Ok(bp.clone());
        }
        let r = match iv.ty.range() {
            Some(r) => r,
            None => return err(ie.pos, format!("index must be an integer, found `{}`", iv.ty.name())),
        };
        if fit(r.0, r.1) > 64 {
            return err(ie.pos, "index range is wider than 64 bits");
        }
        let idx_var = match &ie.k {
            EK::Path(p) if p.len() == 1 => self.lookup(&p[0]),
            _ => None,
        };
        let root = if bp.path.is_empty() { bp.root } else { None };
        let bounded = match (idx_var, root) {
            (Some(i), Some(rt)) => {
                let eqs = &self.f.ranges.e[rt];
                self.f.ranges.b[i].iter().any(|r| *r == rt || eqs.contains(r))
            }
            _ => false,
        };
        let idx64 = self.int_conv(&iv, 64);
        if bounded && r.0 >= 0 {
            self.stats.idx_proven += 1;
        } else {
            if r.1 < 0 {
                return err(ie.pos, "index is always negative");
            }
            let c = self.icmp(IPred::Ult, 64, idx64.clone(), len);
            self.audit_check(ie.pos, 2, format!("index in [{}, {}] is not proven below the runtime length", r.0, r.1), "loop with `for i in 0..len(x)`, or guard with `if i < len(x)`".to_string());
            self.trap_unless(&c, 2);
            self.stats.idx_checked += 1;
            if let (Some(i), Some(rt)) = (idx_var, root) {
                if !self.f.ranges.b[i].contains(&rt) {
                    self.f.ranges.b[i].push(rt);
                }
                if let Some(cur) = self.f.ranges[i] {
                    if let Some(x) = inter(cur, (0, i128::MAX)) {
                        self.f.ranges[i] = Some(x);
                    }
                }
            }
        }
        let el = self.lty(&et);
        let t = self.gep(el, &ptr, vec![(64, idx64)]);
        let mut path = bp.path.clone();
        path.push("[]".into());
        let _ = pos;
        Ok(Place { ptr: t, ty: et, mutable: bp.mutable, root: bp.root, path, var: None })
    }
}
