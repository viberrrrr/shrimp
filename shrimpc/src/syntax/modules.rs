//! Модули: разрешение путей и «сплющивание» дерева модулей в плоскую программу.
//!
//! После парсинга программа — дерево `Program { mods, uses, ... }`. Этот проход:
//!   1. строит таблицу имён каждого модуля (элементы, `use`, glob-импорты);
//!   2. проверяет видимость (`pub`; приватное видно в самом модуле и во вложенных);
//!   3. переписывает каждый путь в канонический «плоский» вид: элемент `geo::vec::dot`
//!      получает имя `geo.vec.dot`, элементы корня сохраняют имя как есть;
//!   4. возвращает одну плоскую `Program`, с которой работает остальной компилятор.
//! Поэтому ни проверка типов, ни кодогенерация про модули ничего не знают.

use crate::syntax::ast::*;
use std::collections::{HashMap, HashSet};

type R<T> = Result<T, String>;

/// Ошибка разрешения имён с позицией.
fn perr<T>(pos: Pos, msg: impl AsRef<str>) -> R<T> {
    Err(format!("{}:{}: error: {}", pos.line, pos.col, msg.as_ref()))
}

/// Вид элемента модуля: функция, структура, enum, `const`, `static`, алиас типа.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Kind {
    Fn,
    Struct,
    Enum,
    Const,
    Static,
    Alias,
}

/// Результат поиска пути: модуль или элемент (с mangled-именем).
#[derive(Clone, Debug)]
enum Res {
    Mod(usize),
    Item { mangled: String, kind: Kind, #[allow(dead_code)] owner: usize },
}

/// Запись в таблице имён модуля: куда ведёт и публична ли.
#[derive(Clone, Debug)]
struct Entry {
    res: Res,
    public: bool,
}

/// Один модуль: имя, родитель, таблицы имён.
struct Mod {
    name: String,
    parent: Option<usize>,
    items: HashMap<String, Entry>,
    uses: Vec<UseDecl>,
}

/// Дерево модулей всей программы.
struct Tree {
    mods: Vec<Mod>,
}

impl Tree {
    /// Путь модуля `a::b` для сообщений.
    fn path_of(&self, m: usize) -> String {
        let mut v = vec![];
        let mut c = m;
        while let Some(p) = self.mods[c].parent {
            v.push(self.mods[c].name.clone());
            c = p;
        }
        v.reverse();
        v.join("::")
    }
    /// Mangled-имя элемента: `a.b.f` (в корне имя не меняется).
    fn mangle(&self, m: usize, name: &str) -> String {
        let p = self.path_of(m).replace("::", ".");
        if p.is_empty() {
            name.to_string()
        } else {
            format!("{}.{}", p, name)
        }
    }
    /// `from` находится внутри `owner` (или это он сам)?
    fn inside(&self, from: usize, owner: usize) -> bool {
        let mut c = Some(from);
        while let Some(x) = c {
            if x == owner {
                return true;
            }
            c = self.mods[x].parent;
        }
        false
    }
    /// Имя модуля для сообщений.
    fn mod_name(&self, m: usize) -> String {
        if self.mods[m].parent.is_none() {
            "crate".into()
        } else {
            self.path_of(m)
        }
    }

    /// Заполняет таблицы имён модуля из его элементов.
    fn build(&mut self, prog: &Program, id: usize) -> R<()> {
        let mut seen: HashMap<String, Pos> = HashMap::new();
        let mut add = |t: &mut Tree, name: &str, pos: Pos, res: Res| -> R<()> {
            if seen.contains_key(name) {
                return perr(pos, format!("`{}` is defined twice in module `{}`\n= label: second definition\n= at {}:{} first definition", name, t.mod_name(id), seen[name].line, seen[name].col));
            }
            seen.insert(name.to_string(), pos);
            t.mods[id].items.insert(name.to_string(), Entry { res, public: prog.public.contains(name) });
            Ok(())
        };
        for f in &prog.fns {
            let r = Res::Item { mangled: self.mangle(id, &f.name), kind: Kind::Fn, owner: id };
            add(self, &f.name, f.pos, r)?;
        }
        for s in &prog.structs {
            let r = Res::Item { mangled: self.mangle(id, &s.name), kind: Kind::Struct, owner: id };
            add(self, &s.name, s.pos, r)?;
        }
        for s in &prog.enums {
            let r = Res::Item { mangled: self.mangle(id, &s.name), kind: Kind::Enum, owner: id };
            add(self, &s.name, s.pos, r)?;
        }
        for s in &prog.consts {
            let r = Res::Item { mangled: self.mangle(id, &s.name), kind: Kind::Const, owner: id };
            add(self, &s.name, s.pos, r)?;
        }
        for s in &prog.statics {
            let r = Res::Item { mangled: self.mangle(id, &s.name), kind: Kind::Static, owner: id };
            add(self, &s.name, s.pos, r)?;
        }
        for s in &prog.aliases {
            let r = Res::Item { mangled: self.mangle(id, &s.name), kind: Kind::Alias, owner: id };
            add(self, &s.name, s.pos, r)?;
        }
        self.mods[id].uses = prog.uses.clone();
        for md in &prog.mods {
            let cid = self.mods.len();
            self.mods.push(Mod { name: md.name.clone(), parent: Some(id), items: HashMap::new(), uses: vec![] });
            add(self, &md.name, md.pos, Res::Mod(cid))?;
            self.build(&md.prog, cid)?;
        }
        Ok(())
    }

    /// Имя в области видимости модуля `m`: собственные элементы, затем `use`, затем glob.
    fn lookup(&self, m: usize, name: &str, depth: usize) -> R<Option<Entry>> {
        if let Some(e) = self.mods[m].items.get(name) {
            return Ok(Some(e.clone()));
        }
        for u in &self.mods[m].uses {
            if !u.glob && u.alias == name {
                if depth > 24 {
                    return perr(u.pos, format!("cyclic `use`: `{}` is imported through itself\n= label: this import leads back to `{}`", name, name));
                }
                return match self.walk(m, &u.path, u.pos, depth + 1)? {
                    Some((res, n)) if n == u.path.len() => Ok(Some(Entry { res, public: u.public })),
                    Some(_) => perr(u.pos, format!("cannot import `{}`: enum variants are used as `Enum::Variant`", u.path.join("::"))),
                    None => perr(u.pos, format!("unresolved import `{}`\n= label: no such item or module", u.path.join("::"))),
                };
            }
        }
        for u in &self.mods[m].uses {
            if u.glob {
                if depth > 24 {
                    return perr(u.pos, "cyclic `use`: glob imports lead back to themselves");
                }
                if let Some((Res::Mod(t), n)) = self.walk(m, &u.path, u.pos, depth + 1)? {
                    if n == u.path.len() {
                        if let Some(e) = self.lookup_in(t, name, m, depth + 1)? {
                            return Ok(Some(Entry { res: e.res, public: u.public }));
                        }
                    }
                }
            }
        }
        Ok(None)
    }

    /// Имя внутри модуля `t` при обращении из `from`: учитывает `pub`.
    fn lookup_in(&self, t: usize, name: &str, from: usize, depth: usize) -> R<Option<Entry>> {
        match self.lookup(t, name, depth)? {
            Some(e) if e.public || self.inside(from, t) => Ok(Some(e)),
            _ => Ok(None),
        }
    }

    /// Идёт по пути из модуля `from`. `Ok(None)`: первый сегмент не найден (встроенное имя либо локальное).
    /// Иначе (результат, сколько сегментов израсходовано): после Enum остаётся имя варианта.
    fn walk(&self, from: usize, segs: &[String], pos: Pos, depth: usize) -> R<Option<(Res, usize)>> {
        let mut cur: Res;
        let mut i = 0;
        match segs[0].as_str() {
            "crate" => {
                cur = Res::Mod(0);
                i = 1;
            }
            "self" => {
                cur = Res::Mod(from);
                i = 1;
            }
            "super" => {
                let mut m = from;
                while i < segs.len() && segs[i] == "super" {
                    m = match self.mods[m].parent {
                        Some(p) => p,
                        None => return perr(pos, "`super` used in the root module\n= label: the root module has no parent"),
                    };
                    i += 1;
                }
                cur = Res::Mod(m);
            }
            first => match self.lookup(from, first, depth)? {
                Some(e) => {
                    cur = e.res;
                    i = 1;
                }
                None => {
                    // `std` видна из любого модуля без `use crate::`
                    if first == "std" {
                        if let Some(Entry { res: Res::Mod(s), .. }) = self.mods[0].items.get("std") {
                            cur = Res::Mod(*s);
                            i = 1;
                        } else {
                            return Ok(None);
                        }
                    } else {
                        return Ok(None);
                    }
                }
            },
        }
        while i < segs.len() {
            match &cur {
                Res::Mod(t) => {
                    let t = *t;
                    match self.lookup(t, &segs[i], depth)? {
                        Some(e) => {
                            if !e.public && !self.inside(from, t) {
                                let what = match &e.res {
                                    Res::Mod(_) => "module",
                                    Res::Item { kind: Kind::Fn, .. } => "function",
                                    Res::Item { kind: Kind::Struct, .. } => "struct",
                                    Res::Item { kind: Kind::Enum, .. } => "enum",
                                    Res::Item { kind: Kind::Const, .. } => "constant",
                                    Res::Item { kind: Kind::Static, .. } => "static",
                                    Res::Item { kind: Kind::Alias, .. } => "type alias",
                                };
                                let kw = match &e.res {
                                    Res::Mod(_) => "mod",
                                    Res::Item { kind: Kind::Fn, .. } => "fn",
                                    Res::Item { kind: Kind::Struct, .. } => "struct",
                                    Res::Item { kind: Kind::Enum, .. } => "enum",
                                    Res::Item { kind: Kind::Const, .. } => "const",
                                    Res::Item { kind: Kind::Static, .. } => "static",
                                    Res::Item { kind: Kind::Alias, .. } => "type",
                                };
                                return perr(
                                    pos,
                                    format!(
                                        "{} `{}` is private\n= label: private {} of module `{}`\n= fix: declare it as `pub {} {}` inside `{}`",
                                        what,
                                        segs[..=i].join("::"),
                                        what,
                                        self.mod_name(t),
                                        kw,
                                        segs[i],
                                        self.mod_name(t)
                                    ),
                                );
                            }
                            cur = e.res;
                            i += 1;
                        }
                        None => {
                            let near = self.mods[t].items.keys().filter(|k| k.to_lowercase() == segs[i].to_lowercase()).cloned().next();
                            let help = match near {
                                Some(n) => format!("\n= help: did you mean `{}`?", n),
                                None => String::new(),
                            };
                            return perr(pos, format!("cannot find `{}` in module `{}`\n= label: not found in `{}`{}", segs[i], self.mod_name(t), self.mod_name(t), help));
                        }
                    }
                }
                Res::Item { kind: Kind::Enum, .. } => return Ok(Some((cur, i))),
                Res::Item { .. } => {
                    return perr(pos, format!("`{}` is not a module\n= label: cannot take `{}` from it", segs[..i].join("::"), segs[i]));
                }
            }
        }
        Ok(Some((cur, i)))
    }
}

/// Переписывает дерево: заменяет пути на mangled-имена и проверяет видимость.
struct Rw<'a> {
    t: &'a Tree,
    m: usize,
    locals: Vec<HashSet<String>>,
    generics: Vec<HashSet<String>>,
}

impl<'a> Rw<'a> {
    fn is_local(&self, n: &str) -> bool {
        self.locals.iter().any(|s| s.contains(n)) || self.generics.iter().any(|s| s.contains(n))
    }
    fn is_generic(&self, n: &str) -> bool {
        self.generics.iter().any(|s| s.contains(n))
    }
    fn bind(&mut self, n: &str) {
        if let Some(s) = self.locals.last_mut() {
            s.insert(n.to_string());
        }
    }

    /// Разрешает путь; возвращает (изменённый путь, вид) либо None для встроенных/локальных имён.
    fn resolve(&self, segs: &[String], pos: Pos) -> R<Option<(Vec<String>, Option<Kind>)>> {
        match self.t.walk(self.m, segs, pos, 0)? {
            None => {
                // имя не найдено в этом модуле. Если оно есть в корне, это типичная ошибка:
                // модули не видят имена родителя без `use` / `super::`
                if self.m != 0 && segs[0] != "crate" {
                    if let Some(Entry { res: Res::Item { .. }, .. }) = self.t.mods[0].items.get(&segs[0]) {
                        return perr(
                            pos,
                            format!(
                                "cannot find `{}` in module `{}`\n= label: `{}` is defined in the crate root, not in this module\n= fix: add `use crate::{};` or write `crate::{}`",
                                segs[0],
                                self.t.mod_name(self.m),
                                segs[0],
                                segs[0],
                                segs[0]
                            ),
                        );
                    }
                }
                Ok(None)
            }
            Some((Res::Mod(id), n)) if n == segs.len() => {
                perr(pos, format!("expected a value or type, found module `{}`\n= label: `{}` is a module", self.t.mod_name(id), segs.join("::")))
            }
            Some((Res::Mod(_), _)) => unreachable!(),
            Some((Res::Item { mangled, kind, .. }, n)) => {
                let mut out = vec![mangled];
                out.extend(segs[n..].iter().cloned());
                Ok(Some((out, Some(kind))))
            }
        }
    }

    fn ty(&mut self, t: &mut TypeExpr) -> R<()> {
        match t {
            TypeExpr::Name(n, args, pos) => {
                for a in args.iter_mut() {
                    self.ty(a)?;
                }
                let segs: Vec<String> = n.split("::").map(|s| s.to_string()).collect();
                if segs.len() == 1 && self.is_generic(&segs[0]) {
                    return Ok(());
                }
                if let Some((p, _)) = self.resolve(&segs, *pos)? {
                    if p.len() != 1 {
                        return perr(*pos, format!("`{}` is not a type", n));
                    }
                    *n = p[0].clone();
                }
            }
            TypeExpr::Array(e, len, _) => {
                self.ty(e)?;
                self.expr(len)?;
            }
            TypeExpr::Ref(e, _, _) | TypeExpr::Slice(e, _) => self.ty(e)?,
            TypeExpr::Range(a, b, _) => {
                self.expr(a)?;
                self.expr(b)?;
            }
            TypeExpr::Const(e) => self.expr(e)?,
            TypeExpr::Unit => {}
        }
        Ok(())
    }

    fn block(&mut self, b: &mut Block) -> R<()> {
        self.locals.push(HashSet::new());
        for s in b.stmts.iter_mut() {
            match s {
                Stmt::Let { name, ty, init, .. } => {
                    if let Some(t) = ty {
                        self.ty(t)?;
                    }
                    if let Some(e) = init {
                        self.expr(e)?;
                    }
                    let n = name.clone();
                    self.bind(&n);
                }
                Stmt::Expr(e) => self.expr(e)?,
            }
        }
        if let Some(t) = &mut b.tail {
            self.expr(t)?;
        }
        self.locals.pop();
        Ok(())
    }

    fn pat(&mut self, p: &mut Pat, pos: Pos) -> R<()> {
        match p {
            Pat::Bind(n) => {
                let n = n.clone();
                self.bind(&n);
            }
            Pat::Variant(en, _v, subs) => {
                if !en.is_empty() {
                    let segs: Vec<String> = en.split("::").map(|s| s.to_string()).collect();
                    if let Some((out, _)) = self.resolve(&segs, pos)? {
                        *en = out[0].clone();
                    }
                }
                for s in subs.iter_mut() {
                    self.pat(s, pos)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn expr(&mut self, e: &mut Expr) -> R<()> {
        let pos = e.pos;
        match &mut e.k {
            EK::Path(p) => {
                if p.len() == 1 && self.is_local(&p[0]) {
                    return Ok(());
                }
                if let Some((np, _)) = self.resolve(p, pos)? {
                    *p = np;
                }
            }
            EK::Call(p, targs, args) => {
                for t in targs.iter_mut() {
                    self.ty(t)?;
                }
                for a in args.iter_mut() {
                    self.expr(a)?;
                }
                if let Some((np, _)) = self.resolve(p, pos)? {
                    *p = np;
                }
            }
            EK::StructLit(n, targs, fields) => {
                for t in targs.iter_mut() {
                    self.ty(t)?;
                }
                for (_, v) in fields.iter_mut() {
                    self.expr(v)?;
                }
                let segs: Vec<String> = n.split("::").map(|s| s.to_string()).collect();
                if let Some((np, _)) = self.resolve(&segs, pos)? {
                    if np.len() != 1 {
                        return perr(pos, format!("`{}` is not a struct", n));
                    }
                    *n = np[0].clone();
                }
            }
            EK::Unary(_, x) | EK::Deref(x) | EK::Field(x, _) | EK::AddrOf(x, _) => self.expr(x)?,
            EK::Cast(x, t) => {
                self.expr(x)?;
                self.ty(t)?;
            }
            EK::Binary(_, a, b) | EK::Assign(_, a, b) | EK::Index(a, b) | EK::ArrayRepeat(a, b) => {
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
                for x in v.iter_mut() {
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
                for a in arms.iter_mut() {
                    self.locals.push(HashSet::new());
                    let ap = a.pos;
                    self.pat(&mut a.pat, ap)?;
                    self.expr(&mut a.body)?;
                    self.locals.pop();
                }
            }
            EK::Block(b) | EK::Loop(b) => self.block(b)?,
            EK::While(c, b) => {
                self.expr(c)?;
                self.block(b)?;
            }
            EK::ParFor(v, lo, hi, b) | EK::For(v, lo, hi, _, b) => {
                self.expr(lo)?;
                self.expr(hi)?;
                self.locals.push(HashSet::new());
                let v = v.clone();
                self.bind(&v);
                self.block(b)?;
                self.locals.pop();
            }
            EK::Return(x) => {
                if let Some(x) = x {
                    self.expr(x)?;
                }
            }
            EK::Int(_) | EK::Float(_) | EK::Bool(_) | EK::Str(_) | EK::Unit | EK::Break | EK::Continue => {}
        }
        Ok(())
    }

    fn with_generics<T>(&mut self, g: &[Generic], f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.generics.push(g.iter().map(|x| x.name.clone()).collect());
        let r = f(self);
        self.generics.pop();
        r
    }
}

/// Выписывает элементы модуля в плоский список под mangled-именами.
fn flatten(tree: &Tree, prog: Program, id: usize, out: &mut Program) -> R<()> {
    let mut rw = Rw { t: tree, m: id, locals: vec![HashSet::new()], generics: vec![] };
    for mut f in prog.fns {
        let g = f.generics.clone();
        rw.with_generics(&g, |rw| {
            for p in f.params.iter_mut() {
                rw.ty(&mut p.ty)?;
            }
            if let Some(r) = &mut f.ret {
                rw.ty(r)?;
            }
            let mut names: HashSet<String> = f.params.iter().map(|p| p.name.clone()).collect();
            if let Some(r) = &f.ret_name {
                names.insert(r.clone());
            }
            names.insert("result".to_string());
            rw.locals.push(names);
            for w in f.wheres.iter_mut() {
                rw.expr(w)?;
            }
            let r = rw.block(&mut f.body);
            rw.locals.pop();
            r
        })?;
        f.name = tree.mangle(id, &f.name);
        out.fns.push(f);
    }
    for mut s in prog.structs {
        let g = s.generics.clone();
        rw.with_generics(&g, |rw| {
            for (_, t) in s.fields.iter_mut() {
                rw.ty(t)?;
            }
            Ok(())
        })?;
        s.name = tree.mangle(id, &s.name);
        out.structs.push(s);
    }
    for mut s in prog.enums {
        let g = s.generics.clone();
        rw.with_generics(&g, |rw| {
            for (_, ts) in s.variants.iter_mut() {
                for t in ts.iter_mut() {
                    rw.ty(t)?;
                }
            }
            Ok(())
        })?;
        s.name = tree.mangle(id, &s.name);
        out.enums.push(s);
    }
    for mut c in prog.consts {
        rw.ty(&mut c.ty)?;
        rw.expr(&mut c.val)?;
        c.name = tree.mangle(id, &c.name);
        out.consts.push(c);
    }
    for mut s in prog.statics {
        rw.ty(&mut s.ty)?;
        s.name = tree.mangle(id, &s.name);
        out.statics.push(s);
    }
    for mut a in prog.aliases {
        rw.ty(&mut a.ty)?;
        if let Some(p) = &mut a.pred {
            rw.locals.push(["self".to_string()].into_iter().collect());
            let r = rw.expr(p);
            rw.locals.pop();
            r?;
        }
        a.name = tree.mangle(id, &a.name);
        out.aliases.push(a);
    }
    // дочерние модули: их id идут подряд в порядке обхода build()
    let mut next = id + 1;
    for md in prog.mods {
        let cid = next;
        next += count_mods(&md.prog) + 1;
        flatten(tree, md.prog, cid, out)?;
    }
    Ok(())
}

/// Число модулей в программе (включая вложенные).
fn count_mods(p: &Program) -> usize {
    p.mods.iter().map(|m| 1 + count_mods(&m.prog)).sum()
}

/// Входная точка: дерево модулей → плоская программа.
pub fn resolve(prog: Program) -> R<Program> {
    if prog.mods.is_empty() && prog.uses.is_empty() {
        return Ok(prog); // модулей нет: ничего не меняется
    }
    let mut tree = Tree { mods: vec![Mod { name: String::new(), parent: None, items: HashMap::new(), uses: vec![] }] };
    tree.build(&prog, 0)?;
    // все `use` должны разрешаться, даже если не используются
    for m in 0..tree.mods.len() {
        for u in tree.mods[m].uses.clone() {
            if u.glob {
                match tree.walk(m, &u.path, u.pos, 0)? {
                    Some((Res::Mod(_), n)) if n == u.path.len() => {}
                    _ => return perr(u.pos, format!("`{}` is not a module\n= label: glob imports need a module", u.path.join("::"))),
                }
            } else {
                tree.lookup(m, &u.alias, 0)?;
            }
        }
    }
    let mut out = Program::default();
    flatten(&tree, prog, 0, &mut out)?;
    Ok(out)
}
