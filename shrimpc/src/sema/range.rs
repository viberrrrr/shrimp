//! Анализ диапазонов: поток-чувствительное состояние `Rs` (интервалы переменных,
//! факты `i < len(x)`, `len(x) == len(y)`, разностные ограничения `a - b <= c`)
//! и арифметика над интервалами. Здесь нет ни строчки генерации кода.

use crate::prelude::*;

/// Поточное состояние знаний о переменных: диапазоны, отношения `i < len(x)`, «перемещён ли Vec».
#[derive(Clone, Default)]
pub struct Rs {
    /// диапазон каждой переменной (`None` — не целая)
    pub r: Vec<Option<Rg>>,
    /// `b[i]` — коллекции `x`, для которых доказано `i < len(x)`
    pub b: Vec<Vec<usize>>,
    /// Vec перемещён (в этой точке программы)
    pub m: Vec<bool>,
    /// `e[x]` — коллекции с длиной, равной `len(x)`
    pub e: Vec<Vec<usize>>,
    /// разностные ограничения: (j, c) в `d[i]` значит `v_i - v_j <= c`
    pub d: Vec<Vec<(usize, i128)>>,
}

impl std::ops::Index<usize> for Rs {
    type Output = Option<Rg>;
    fn index(&self, i: usize) -> &Option<Rg> {
        &self.r[i]
    }
}

impl std::ops::IndexMut<usize> for Rs {
    fn index_mut(&mut self, i: usize) -> &mut Option<Rg> {
        &mut self.r[i]
    }
}

impl Rs {
    pub fn len(&self) -> usize {
        self.r.len()
    }
    pub fn resize(&mut self, n: usize) {
        self.r.resize(n, None);
        self.b.resize(n, vec![]);
        self.m.resize(n, false);
        self.e.resize(n, vec![]);
        self.d.resize(n, vec![]);
    }
    pub fn push(&mut self, x: Option<Rg>) {
        self.r.push(x);
        self.b.push(vec![]);
        self.m.push(false);
        self.e.push(vec![]);
        self.d.push(vec![]);
    }
    /// `v_i - v_j <= c`
    pub fn add_diff(&mut self, i: usize, j: usize, c: i128) {
        if i == j || i >= self.d.len() || j >= self.d.len() {
            return;
        }
        for e in self.d[i].iter_mut() {
            if e.0 == j {
                if c < e.1 {
                    e.1 = c;
                }
                return;
            }
        }
        self.d[i].push((j, c));
    }
    /// наименьшая известная верхняя граница `v_i - v_j` (кратчайший путь по ограничениям)
    pub fn max_diff(&self, i: usize, j: usize) -> Option<i128> {
        if i == j {
            return Some(0);
        }
        let n = self.d.len();
        if i >= n || j >= n {
            return None;
        }
        // Беллман-Форд от j: ребро v -> u с весом c для каждого (v, c) в d[u]
        let mut dist: Vec<Option<i128>> = vec![None; n];
        dist[j] = Some(0);
        for _ in 0..n.min(24) {
            let mut ch = false;
            for u in 0..n {
                for &(v, c) in &self.d[u] {
                    if let Some(dv) = dist[v] {
                        let nd = dv + c;
                        if dist[u].map_or(true, |x| nd < x) {
                            dist[u] = Some(nd);
                            ch = true;
                        }
                    }
                }
            }
            if !ch {
                break;
            }
        }
        dist[i]
    }
    /// переменная x получила новое значение: забыть все отношения с ней
    pub fn forget_rel(&mut self, x: usize) {
        if x < self.d.len() {
            self.d[x].clear();
        }
        for d in self.d.iter_mut() {
            d.retain(|e| e.0 != x);
        }
    }
    /// временная переменная `from` становится переменной `to` (результат вызова связывается с `let`)
    pub fn rename(&mut self, from: usize, to: usize) {
        if from >= self.d.len() || to >= self.d.len() {
            return;
        }
        let own = std::mem::take(&mut self.d[from]);
        for (j, c) in own {
            self.add_diff(to, j, c);
        }
        for i in 0..self.d.len() {
            let hits: Vec<i128> = self.d[i].iter().filter(|e| e.0 == from).map(|e| e.1).collect();
            for c in hits {
                self.add_diff(i, to, c);
            }
        }
        self.forget_rel(from);
        if let Some(r) = self.r[from] {
            self.r[to] = match self.r[to] {
                Some(cur) => inter(cur, r).or(Some(cur)),
                None => None,
            };
        }
    }
    /// забыть все отношения «i < len(x)» про x (длина могла измениться)
    pub fn forget_len(&mut self, x: usize) {
        self.forget_rel(x);
        for b in self.b.iter_mut() {
            b.retain(|y| *y != x);
        }
        for e in self.e.iter_mut() {
            e.retain(|y| *y != x);
        }
        if x < self.e.len() {
            self.e[x].clear();
        }
    }
}

/// Факты, которые условие даёт веткам: отдельно для «истинно» (`*pos`) и «ложно» (`*neg`).
pub struct Facts {
    pub pos: Vec<(usize, Rg)>,
    pub neg: Vec<(usize, Rg)>,
    pub bpos: Vec<(usize, usize)>, // i < len(x), если условие истинно
    pub bneg: Vec<(usize, usize)>, // i < len(x), если условие ложно
    pub epos: Vec<(usize, usize)>, // len(x) == len(y), если условие истинно
    pub eneg: Vec<(usize, usize)>, // len(x) == len(y), если условие ложно
    pub rpos: Vec<(usize, usize, i128)>, // v_i - v_j <= c, если условие истинно
    pub rneg: Vec<(usize, usize, i128)>, // то же, если условие ложно
}

impl Facts {
    pub fn none() -> Facts {
        Facts { pos: vec![], neg: vec![], bpos: vec![], bneg: vec![], epos: vec![], eneg: vec![], rpos: vec![], rneg: vec![] }
    }
}

/// Интервальная арифметика `+ - * / %` и т. д.; `None`, если результат не вычисляется точно.
pub fn rng_arith(op: &str, a: Rg, b: Rg) -> Option<Rg> {
    match op {
        "+" => Some((a.0.checked_add(b.0)?, a.1.checked_add(b.1)?)),
        "-" => Some((a.0.checked_sub(b.1)?, a.1.checked_sub(b.0)?)),
        "*" => {
            let c = [a.0.checked_mul(b.0)?, a.0.checked_mul(b.1)?, a.1.checked_mul(b.0)?, a.1.checked_mul(b.1)?];
            Some((*c.iter().min().unwrap(), *c.iter().max().unwrap()))
        }
        _ => None,
    }
}
