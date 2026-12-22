//! Сужение диапазонов по условиям и доказательство сравнений.
//!
//! `decide` пытается решить `l op r` без кода: сначала по интервалам, затем по разностным
//! ограничениям (Беллман-Форд в `Rs::max_diff`), затем по фактам `i < len(x)`.
//! `apply_pos` / `apply_neg` переносят факты условия в состояние ветки `then` / `else`.

use crate::prelude::*;

/// Сужает пару интервалов при истинности `l op r` (например, из `a < b` следует `a.hi <= b.hi - 1`).
pub fn cmp_constrain(op: &str, l: Rg, r: Rg) -> (Rg, Rg) {
    match op {
        "<" => ((l.0, l.1.min(r.1.saturating_sub(1))), (r.0.max(l.0.saturating_add(1)), r.1)),
        "<=" => ((l.0, l.1.min(r.1)), (r.0.max(l.0), r.1)),
        ">" => ((l.0.max(r.0.saturating_add(1)), l.1), (r.0, r.1.min(l.1.saturating_sub(1)))),
        ">=" => ((l.0.max(r.0), l.1), (r.0, r.1.min(l.1))),
        "==" => {
            let i = inter(l, r).unwrap_or(l);
            (i, inter(l, r).unwrap_or(r))
        }
        _ => {
            // !=
            let nl = if r.0 == r.1 && r.0 == l.0 && l.0 < l.1 {
                (l.0 + 1, l.1)
            } else if r.0 == r.1 && r.0 == l.1 && l.0 < l.1 {
                (l.0, l.1 - 1)
            } else {
                l
            };
            let nr = if l.0 == l.1 && l.0 == r.0 && r.0 < r.1 {
                (r.0 + 1, r.1)
            } else if l.0 == l.1 && l.0 == r.1 && r.0 < r.1 {
                (r.0, r.1 - 1)
            } else {
                r
            };
            (nl, nr)
        }
    }
}

/// Оператор сравнения, истинный ровно тогда, когда исходный ложен (`<` -> `>=`).
pub fn negate_cmp(op: &str) -> &'static str {
    match op {
        "<" => ">=",
        "<=" => ">",
        ">" => "<=",
        ">=" => "<",
        "==" => "!=",
        _ => "==",
    }
}

impl Compiler {
    /// Индекс переменной, если выражение — просто имя целой переменной с отслеживаемым диапазоном.
    pub(crate) fn var_of(&self, e: &Expr) -> Option<usize> {
        if let EK::Path(p) = &e.k {
            if p.len() == 1 {
                if let Some(id) = self.lookup(&p[0]) {
                    if self.f.ranges[id].is_some() {
                        return Some(id);
                    }
                }
            }
        }
        None
    }

    /// Пересекает диапазоны переменных с фактами условия.
    pub fn apply(&mut self, facts: &[(usize, Rg)]) {
        for (id, r) in facts {
            if let Some(cur) = self.f.ranges[*id] {
                if let Some(i) = inter(cur, *r) {
                    self.f.ranges[*id] = Some(i);
                }
            }
        }
    }

    /// Запоминает равенства длин `len(x) == len(y)` (симметрично).
    pub(crate) fn add_eq(&mut self, pairs: &[(usize, usize)]) {
        for (x, y) in pairs {
            if !self.f.ranges.e[*x].contains(y) {
                self.f.ranges.e[*x].push(*y);
            }
            if !self.f.ranges.e[*y].contains(x) {
                self.f.ranges.e[*y].push(*x);
            }
        }
    }

    /// Применяет факты «условие истинно» к текущему состоянию (ветка `then`).
    pub fn apply_pos(&mut self, f: &Facts) {
        self.apply(&f.pos);
        for (i, x) in &f.bpos {
            if !self.f.ranges.b[*i].contains(x) {
                self.f.ranges.b[*i].push(*x);
            }
        }
        self.add_eq(&f.epos);
        for (i, j, c) in &f.rpos {
            self.f.ranges.add_diff(*i, *j, *c);
        }
    }

    /// Применяет факты «условие ложно» к текущему состоянию (ветка `else`).
    pub fn apply_neg(&mut self, f: &Facts) {
        self.apply(&f.neg);
        for (i, x) in &f.bneg {
            if !self.f.ranges.b[*i].contains(x) {
                self.f.ranges.b[*i].push(*x);
            }
        }
        self.add_eq(&f.eneg);
        for (i, j, c) in &f.rneg {
            self.f.ranges.add_diff(*i, *j, *c);
        }
    }

    /// `len(x)` для среза/Vec-переменной x -> id переменной
    pub fn len_root(&self, e: &Expr) -> Option<usize> {
        if let EK::Call(p, _, a) = &e.k {
            if p.len() == 1 && p[0] == "len" && a.len() == 1 {
                if let EK::Path(q) = &a[0].k {
                    if q.len() == 1 {
                        let id = self.lookup(&q[0])?;
                        if matches!(self.f.vars[id].ty, Ty::Slice(_) | Ty::Vec(_)) {
                            return Some(id);
                        }
                    }
                }
            }
        }
        None
    }

    /// Распознаёт сравнение индекса с длиной (`i < len(x)` и зеркальные формы) и возвращает `(i, x, op)`.
    pub(crate) fn bound_rel(&self, op: &str, l: &Expr, r: &Expr) -> Option<(usize, usize, String)> {
        if let (Some(i), Some(x)) = (self.var_of(l), self.len_root(r)) {
            return Some((i, x, op.to_string()));
        }
        if let (Some(x), Some(i)) = (self.len_root(l), self.var_of(r)) {
            let f = match op {
                "<" => ">",
                "<=" => ">=",
                ">" => "<",
                ">=" => "<=",
                o => o,
            };
            return Some((i, x, f.to_string()));
        }
        None
    }

    /// Линейная форма `var + const` (или просто const).
    pub fn lin(&self, e: &Expr) -> Option<(Option<usize>, i128)> {
        match &e.k {
            EK::Int(c) => Some((None, *c)),
            EK::Path(_) => self.var_of(e).map(|v| (Some(v), 0)),
            EK::Binary("+", a, b) => match (self.lin(a)?, self.lin(b)?) {
                ((v, o), (None, c)) | ((None, c), (v, o)) => Some((v, o + c)),
                _ => None,
            },
            EK::Binary("-", a, b) => match (self.lin(a)?, self.lin(b)?) {
                ((v, o), (None, c)) => Some((v, o - c)),
                _ => None,
            },
            _ => None,
        }
    }

    /// Доказан ли факт `i < len(x)` (напрямую или через равную по длине коллекцию).
    pub(crate) fn bound_holds(&self, i: usize, x: usize) -> bool {
        self.f.ranges.b[i].iter().any(|r| *r == x || self.f.ranges.e[x].contains(r))
    }

    /// Можно ли доказать сравнение `l op r` по интервалам, разностным ограничениям и фактам про len?
    pub(crate) fn decide(&self, op: &str, l: &Expr, r: &Expr, ra: Rg, rb: Rg) -> Option<bool> {
        let by = |dmin: Option<i128>, dmax: Option<i128>| -> Option<bool> {
            match op {
                "<" => {
                    if dmax.map_or(false, |x| x < 0) {
                        Some(true)
                    } else if dmin.map_or(false, |x| x >= 0) {
                        Some(false)
                    } else {
                        None
                    }
                }
                "<=" => {
                    if dmax.map_or(false, |x| x <= 0) {
                        Some(true)
                    } else if dmin.map_or(false, |x| x > 0) {
                        Some(false)
                    } else {
                        None
                    }
                }
                ">" => {
                    if dmin.map_or(false, |x| x > 0) {
                        Some(true)
                    } else if dmax.map_or(false, |x| x <= 0) {
                        Some(false)
                    } else {
                        None
                    }
                }
                ">=" => {
                    if dmin.map_or(false, |x| x >= 0) {
                        Some(true)
                    } else if dmax.map_or(false, |x| x < 0) {
                        Some(false)
                    } else {
                        None
                    }
                }
                "==" | "!=" => {
                    let eq = if dmin == Some(0) && dmax == Some(0) {
                        Some(true)
                    } else if dmin.map_or(false, |x| x > 0) || dmax.map_or(false, |x| x < 0) {
                        Some(false)
                    } else {
                        None
                    };
                    eq.map(|b| if op == "==" { b } else { !b })
                }
                _ => None,
            }
        };
        // 1. интервалы: разность a - b лежит в [ra.0 - rb.1, ra.1 - rb.0]
        if let Some(d) = by(Some(ra.0 - rb.1), Some(ra.1 - rb.0)) {
            return Some(d);
        }
        // 2. разностные ограничения между переменными
        if let (Some((Some(va), oa)), Some((Some(vb), ob))) = (self.lin(l), self.lin(r)) {
            let k = oa - ob;
            let hi = self.f.ranges.max_diff(va, vb).map(|x| x + k);
            let lo = self.f.ranges.max_diff(vb, va).map(|x| k - x);
            let hi = match hi {
                Some(h) => Some(h.min(ra.1 - rb.0)),
                None => Some(ra.1 - rb.0),
            };
            let lo = match lo {
                Some(l2) => Some(l2.max(ra.0 - rb.1)),
                None => Some(ra.0 - rb.1),
            };
            if let Some(d) = by(lo, hi) {
                return Some(d);
            }
        }
        None
    }
}
