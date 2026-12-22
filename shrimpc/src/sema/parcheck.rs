//! Проверка `par for` на отсутствие гонок данных (чисто синтаксическая).
//!
//! Правила: итерация пишет только в `a[i]` (индекс ровно переменная цикла, допустимы цепочки
//! `.поле` / `[j]`), записываемый массив читается только как `a[i]` или `len(a)`, внешние
//! скаляры не присваиваются, нет `&mut` на внешние переменные, `print`, `break`, `return`
//! и вложенного `par for`. Результат — множество используемых и записываемых внешних имён.

use crate::prelude::*;

/// Ошибка проверки `par for` с позицией.
pub fn perr<T>(pos: Pos, msg: impl AsRef<str>) -> R<T> {
    Err(format!("{}:{}: error: {}", pos.line, pos.col, msg.as_ref()))
}

/// Как внешний массив используется в теле `par for`: читается или пишется.
#[derive(Clone, Copy, PartialEq)]
pub enum U {
    Same,  // a[i]
    Other, // a[что-то другое]
    Len,   // len(a)
    Whole, // любое иное использование
}

/// Итог анализа тела: какие внешние имена читаются и какие записываются.
pub struct ParInfo {
    /// внешние имена в порядке первого использования
    pub used: Vec<String>,
    /// внешние массивы, в которые тело пишет `a[i] = ...`
    pub written: HashSet<String>,
}

/// Состояние обхода тела `par for`.
pub struct An<'a> {
    pub outer: &'a HashSet<String>,
    pub lv: String,
    pub locals: Vec<HashSet<String>>,
    pub used: Vec<String>,
    pub uses: Vec<(String, U, Pos)>,
    pub written: HashSet<String>,
    pub loops: usize,
}

impl<'a> An<'a> {
    /// Объявлено ли имя внутри тела цикла.
    fn is_local(&self, n: &str) -> bool {
        self.locals.iter().any(|s| s.contains(n))
    }
    /// Внешнее ли имя: объявлено вне цикла и не затенено локальным.
    fn is_outer(&self, n: &str) -> bool {
        self.outer.contains(n) && !self.is_local(n)
    }
    /// Запоминает использование внешнего имени (имя, вид, позиция); итоговая проверка правил — в `analyze`.
    fn mark(&mut self, n: &str, k: U, pos: Pos) {
        if !self.used.iter().any(|x| x == n) {
            self.used.push(n.to_string());
        }
        self.uses.push((n.to_string(), k, pos));
    }
    /// Это ровно переменная цикла.
    fn is_lv(&self, e: &Expr) -> bool {
        matches!(&e.k, EK::Path(p) if p.len() == 1 && p[0] == self.lv && self.locals.first().map_or(false, |s| s.contains(&self.lv)))
    }
    /// Имя, если выражение — одиночный путь.
    fn path1<'b>(&self, e: &'b Expr) -> Option<&'b str> {
        match &e.k {
            EK::Path(p) if p.len() == 1 => Some(p[0].as_str()),
            _ => None,
        }
    }

    /// Обходит блок: объявления расширяют множество локальных имён.
    fn block(&mut self, b: &Block) -> R<()> {
        self.locals.push(HashSet::new());
        for s in &b.stmts {
            match s {
                Stmt::Let { name, init, .. } => {
                    if let Some(e) = init {
                        self.expr(e)?;
                    }
                    self.locals.last_mut().unwrap().insert(name.clone());
                }
                Stmt::Expr(e) => self.expr(e)?,
            }
        }
        if let Some(t) = &b.tail {
            self.expr(t)?;
        }
        self.locals.pop();
        Ok(())
    }

    /// левая часть присваивания / `&mut`-заём
    fn place(&mut self, lhs: &Expr, what: &str) -> R<()> {
        let mut cur = lhs;
        let mut inner: Vec<&Expr> = vec![];
        loop {
            match &cur.k {
                EK::Field(x, _) => cur = x,
                EK::Deref(x) => cur = x,
                EK::Index(x, i) => {
                    if let Some(a) = self.path1(x) {
                        if self.is_outer(a) {
                            let a = a.to_string();
                            if !self.is_lv(i) {
                                return perr(
                                    lhs.pos,
                                    format!(
                                        "`{}[…]` is written with an index other than the loop variable\n= label: two iterations could write the same element\n= help: index with exactly `{}` (`{}[{}]`); other patterns cannot be proven race-free",
                                        a, self.lv, a, self.lv
                                    ),
                                );
                            }
                            self.mark(&a, U::Same, cur.pos);
                            self.written.insert(a);
                        }
                        break;
                    }
                    inner.push(i);
                    cur = x;
                }
                EK::Path(p) if p.len() == 1 => {
                    if self.is_outer(&p[0]) {
                        return perr(
                            lhs.pos,
                            format!(
                                "cannot {} `{}` inside `par for`: iterations run at the same time\n= label: written from every iteration\n= help: write an array element indexed by the loop variable (`out[{}]`), or accumulate in a variable declared inside the loop body",
                                what, p[0], self.lv
                            ),
                        );
                    }
                    break;
                }
                _ => return perr(lhs.pos, format!("cannot {} this place inside `par for`\n= help: only `a[{}]`-style elements and local variables can be written", what, self.lv)),
            }
        }
        for i in inner {
            self.expr(i)?;
        }
        Ok(())
    }

    /// Обходит выражение и проверяет все правила `par for`.
    fn expr(&mut self, e: &Expr) -> R<()> {
        let pos = e.pos;
        match &e.k {
            EK::Path(p) => {
                if p.len() == 1 && self.is_outer(&p[0]) {
                    let n = p[0].clone();
                    self.mark(&n, U::Whole, pos);
                }
            }
            EK::Index(b, i) => {
                if let Some(a) = self.path1(b) {
                    if self.is_outer(a) {
                        let a = a.to_string();
                        let k = if self.is_lv(i) { U::Same } else { U::Other };
                        self.mark(&a, k, b.pos);
                        return self.expr(i);
                    }
                }
                self.expr(b)?;
                self.expr(i)?;
            }
            EK::Call(path, _, args) => {
                if path.len() == 1 {
                    match path[0].as_str() {
                        "print" | "println" => {
                            return perr(pos, "`println` inside `par for`: output order would be nondeterministic\n= help: store results in an array and print after the loop");
                        }
                        "len" if args.len() == 1 => {
                            if let Some(a) = self.path1(&args[0]) {
                                if self.is_outer(a) {
                                    let a = a.to_string();
                                    self.mark(&a, U::Len, pos);
                                    return Ok(());
                                }
                            }
                        }
                        _ => {}
                    }
                }
                for a in args {
                    self.expr(a)?;
                }
            }
            EK::AddrOf(x, m) => {
                if *m {
                    // `&mut a[i]` допустим, прочие `&mut` внешних переменных нет
                    self.place(x, "borrow mutably")?;
                } else {
                    self.expr(x)?;
                }
            }
            EK::Assign(_, l, r) => {
                self.place(l, "assign to")?;
                self.expr(r)?;
            }
            EK::Unary(_, x) | EK::Deref(x) | EK::Field(x, _) | EK::Cast(x, _) => self.expr(x)?,
            EK::Binary(_, a, b) | EK::ArrayRepeat(a, b) => {
                self.expr(a)?;
                self.expr(b)?;
            }
            EK::Slice(a, lo, hi) => {
                self.expr(a)?;
                if let Some(x) = lo {
                    self.expr(x)?;
                }
                if let Some(x) = hi {
                    self.expr(x)?;
                }
            }
            EK::ArrayLit(v) => {
                for x in v {
                    self.expr(x)?;
                }
            }
            EK::StructLit(_, _, fs) => {
                for (_, x) in fs {
                    self.expr(x)?;
                }
            }
            EK::If(c, b, el) => {
                self.expr(c)?;
                self.block(b)?;
                if let Some(x) = el {
                    self.expr(x)?;
                }
            }
            EK::Match(s, arms) => {
                self.expr(s)?;
                for a in arms {
                    self.locals.push(HashSet::new());
                    pat_binds(&a.pat, self.locals.last_mut().unwrap());
                    self.expr(&a.body)?;
                    self.locals.pop();
                }
            }
            EK::Block(b) => self.block(b)?,
            EK::While(c, b) => {
                self.expr(c)?;
                self.loops += 1;
                self.block(b)?;
                self.loops -= 1;
            }
            EK::Loop(b) => {
                self.loops += 1;
                self.block(b)?;
                self.loops -= 1;
            }
            EK::For(v, lo, hi, _, b) => {
                self.expr(lo)?;
                self.expr(hi)?;
                self.locals.push([v.clone()].into_iter().collect());
                self.loops += 1;
                self.block(b)?;
                self.loops -= 1;
                self.locals.pop();
            }
            EK::ParFor(..) => return perr(pos, "`par for` cannot be nested\n= help: parallelize the outer loop only"),
            EK::Return(_) => return perr(pos, "`return` cannot be used inside `par for`\n= help: iterations are independent; finish the iteration with `continue`"),
            EK::Break => {
                if self.loops == 0 {
                    return perr(pos, "`break` cannot be used inside `par for`\n= help: other iterations may already be running; use `continue` to skip the rest of this one");
                }
            }
            EK::Continue | EK::Int(_) | EK::Float(_) | EK::Bool(_) | EK::Str(_) | EK::Unit => {}
        }
        Ok(())
    }
}

/// Имена, которые вводит паттерн.
pub fn pat_binds(p: &Pat, out: &mut HashSet<String>) {
    match p {
        Pat::Bind(n) => {
            out.insert(n.clone());
        }
        Pat::Variant(_, _, subs) => {
            for s in subs {
                pat_binds(s, out);
            }
        }
        _ => {}
    }
}

/// Анализирует тело `par for`: гарантирует отсутствие гонок или объясняет, где они возможны.
pub fn analyze(body: &Block, lv: &str, outer: &HashSet<String>, pos: Pos) -> R<ParInfo> {
    let mut a = An { outer, lv: lv.to_string(), locals: vec![[lv.to_string()].into_iter().collect()], used: vec![], uses: vec![], written: HashSet::new(), loops: 0 };
    a.block(body)?;
    // записываемый массив читается только как a[i] или len(a)
    for (n, k, p) in &a.uses {
        if a.written.contains(n) && matches!(k, U::Other | U::Whole) {
            let what = if *k == U::Other { format!("`{}[…]` is read with another index", n) } else { format!("`{}` is used as a whole", n) };
            return perr(
                *p,
                format!(
                    "{} while the loop writes `{}[{}]`\n= label: this may observe another iteration's write\n= help: read it only as `{}[{}]` (or `len({})`), or copy it to another array before the loop",
                    what, n, lv, n, lv, n
                ),
            );
        }
    }
    let _ = pos;
    Ok(ParInfo { used: a.used, written: a.written })
}
