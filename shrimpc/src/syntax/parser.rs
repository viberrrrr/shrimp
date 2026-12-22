//! Парсер: токены -> `ast::Program`. Рекурсивный спуск; ошибки возвращаются строкой `L:C: error: …`.

use crate::syntax::ast::*;
use crate::syntax::lexer::{Tok, Token};

type R<T> = Result<T, String>;

/// Рекурсивный спуск с приоритетами операторов для бинарных выражений.
pub struct Parser {
    t: Vec<Token>,
    i: usize,
    no_struct: bool,
}

/// Разбирает токены в `Program` (список функций, структур, enum, констант, модулей и импортов).
pub fn parse(toks: Vec<Token>) -> R<Program> {
    let mut p = Parser { t: toks, i: 0, no_struct: false };
    p.program()
}

impl Parser {
    /// Позиция текущего токена.
    fn pos(&self) -> Pos {
        let t = &self.t[self.i];
        Pos { line: t.line, col: t.col }
    }
    /// Текущий токен.
    fn peek(&self) -> &Tok {
        &self.t[self.i].t
    }
    /// Токен на `n` позиций впереди.
    fn peek_at(&self, n: usize) -> &Tok {
        let j = (self.i + n).min(self.t.len() - 1);
        &self.t[j].t
    }
    /// Ошибка разбора с описанием найденного токена.
    fn err<T>(&self, msg: &str) -> R<T> {
        let t = &self.t[self.i];
        Err(format!("{}:{}: error: {} (found {})", t.line, t.col, msg, self.describe()))
    }
    /// Текст текущего токена для сообщений («found `}`»).
    fn describe(&self) -> String {
        match self.peek() {
            Tok::Id(s) => format!("`{}`", s),
            Tok::Int(v) => format!("`{}`", v),
            Tok::Flt(v) => format!("`{}`", v),
            Tok::Str(_) => "string".into(),
            Tok::Sym(s) => format!("`{}`", s),
            Tok::Eof => "end of file".into(),
        }
    }
    /// Текущий токен — данный символ.
    fn is_sym(&self, s: &str) -> bool {
        matches!(self.peek(), Tok::Sym(x) if *x == s)
    }
    /// Съедает символ, если он текущий.
    fn eat(&mut self, s: &str) -> bool {
        if self.is_sym(s) {
            self.i += 1;
            true
        } else {
            false
        }
    }
    /// Требует данный символ.
    fn expect(&mut self, s: &str) -> R<()> {
        if self.eat(s) {
            Ok(())
        } else {
            self.err(&format!("expected `{}`", s))
        }
    }
    /// Текущий токен — данное ключевое слово.
    fn is_kw(&self, k: &str) -> bool {
        matches!(self.peek(), Tok::Id(x) if x == k)
    }
    /// Съедает ключевое слово, если оно текущее.
    fn eat_kw(&mut self, k: &str) -> bool {
        if self.is_kw(k) {
            self.i += 1;
            true
        } else {
            false
        }
    }
    /// Требует данное ключевое слово.
    fn expect_kw(&mut self, k: &str) -> R<()> {
        if self.eat_kw(k) {
            Ok(())
        } else {
            self.err(&format!("expected `{}`", k))
        }
    }
    /// Читает идентификатор (не зарезервированное слово).
    fn ident(&mut self) -> R<String> {
        if let Tok::Id(s) = self.peek().clone() {
            if !is_reserved(&s) {
                self.i += 1;
                return Ok(s);
            }
        }
        self.err("expected identifier")
    }
    // `>` immediately followed by `>` (no space)
    /// Идут ли `n` следующих токенов вплотную (для `>>`, `..=`, `+%`).
    fn adjacent(&self, n: usize) -> bool {
        self.i + n < self.t.len() && self.t[self.i + n].start == self.t[self.i + n - 1].start + 1
    }

    /// Верхний уровень файла.
    fn program(&mut self) -> R<Program> {
        self.items(false)
    }

    /// Дерево `use`: пути, группы `{a, b}`, `as`, glob `*`.
    fn use_tree(&mut self, prefix: Vec<String>, public: bool, pos: Pos, out: &mut Vec<UseDecl>) -> R<()> {
        if self.eat("{") {
            while !self.eat("}") {
                self.use_tree(prefix.clone(), public, pos, out)?;
                if !self.eat(",") {
                    self.expect("}")?;
                    break;
                }
            }
            return Ok(());
        }
        if self.eat("*") {
            out.push(UseDecl { path: prefix, alias: String::new(), glob: true, public, pos });
            return Ok(());
        }
        let mut path = prefix;
        path.push(self.ident()?);
        if self.eat("::") {
            return self.use_tree(path, public, pos, out);
        }
        let alias = if self.eat_kw("as") { self.ident()? } else { path.last().unwrap().clone() };
        out.push(UseDecl { path, alias, glob: false, public, pos });
        Ok(())
    }

    /// Элементы: `fn`, `struct`, `enum`, `const`, `static`, `type`, `mod`, `use` с `pub`. `nested` — внутри `mod { … }`.
    fn items(&mut self, nested: bool) -> R<Program> {
        let mut p = Program::default();
        loop {
            if nested && self.is_sym("}") {
                break;
            }
            if *self.peek() == Tok::Eof {
                if nested {
                    return self.err("expected `}` to close the module");
                }
                break;
            }
            let mut attrs = vec![];
            while self.eat("@") {
                attrs.push(self.ident()?);
            }
            let public = self.eat_kw("pub");
            let pos = self.pos();
            if self.eat_kw("use") {
                let mut v = vec![];
                self.use_tree(vec![], public, pos, &mut v)?;
                self.expect(";")?;
                p.uses.extend(v);
                continue;
            }
            if self.eat_kw("mod") {
                let name = self.ident()?;
                if self.eat(";") {
                    p.mods.push(ModDef { name: name.clone(), prog: Program::default(), public, external: true, pos });
                } else {
                    self.expect("{")?;
                    let inner = self.items(true)?;
                    self.expect("}")?;
                    p.mods.push(ModDef { name: name.clone(), prog: inner, public, external: false, pos });
                }
                if public {
                    p.public.insert(name);
                }
                continue;
            }
            let before = (p.fns.len(), p.structs.len(), p.enums.len(), p.consts.len(), p.statics.len(), p.aliases.len());
            if self.eat_kw("fn") {
                let f = self.fn_def(attrs, pos, false)?;
                p.fns.push(f);
            } else if self.eat_kw("extern") {
                self.expect_kw("fn")?;
                let f = self.fn_def(attrs, pos, true)?;
                p.fns.push(f);
            } else if self.eat_kw("struct") {
                let name = self.ident()?;
                let generics = self.generics()?;
                self.expect("{")?;
                let mut fields = vec![];
                while !self.eat("}") {
                    self.eat_kw("pub"); // поля всегда публичные; `pub` допускается для читаемости
                    let f = self.ident()?;
                    self.expect(":")?;
                    let t = self.ty()?;
                    fields.push((f, t));
                    if !self.eat(",") {
                        self.expect("}")?;
                        break;
                    }
                }
                p.structs.push(StructDef { name, generics, fields, pos });
            } else if self.eat_kw("enum") {
                let name = self.ident()?;
                let generics = self.generics()?;
                self.expect("{")?;
                let mut variants = vec![];
                while !self.eat("}") {
                    let v = self.ident()?;
                    let mut tys = vec![];
                    if self.eat("(") {
                        while !self.eat(")") {
                            tys.push(self.ty()?);
                            if !self.eat(",") {
                                self.expect(")")?;
                                break;
                            }
                        }
                    }
                    variants.push((v, tys));
                    if !self.eat(",") {
                        self.expect("}")?;
                        break;
                    }
                }
                p.enums.push(EnumDef { name, generics, variants, pos });
            } else if self.eat_kw("const") {
                let name = self.ident()?;
                self.expect(":")?;
                let ty = self.ty()?;
                self.expect("=")?;
                let val = self.expr()?;
                self.expect(";")?;
                p.consts.push(ConstDef { name, ty, val, pos });
            } else if self.eat_kw("static") {
                self.expect_kw("mut")?;
                let name = self.ident()?;
                self.expect(":")?;
                let ty = self.ty()?;
                self.expect(";")?;
                p.statics.push(StaticDef { name, ty, pos });
            } else if self.eat_kw("type") {
                let name = self.ident()?;
                self.expect("=")?;
                let ty = self.ty()?;
                let (mut pred, mut pred_pos, mut pred_len) = (None, Pos::default(), 0usize);
                if self.eat_kw("where") {
                    pred_pos = self.pos();
                    let start = self.i;
                    pred = Some(self.expr()?);
                    // длина предиката в символах (для подчёркивания): до `;` на той же строке
                    let (a, b) = (&self.t[start], &self.t[self.i]);
                    if a.line == b.line && b.col > a.col {
                        pred_len = (b.col - a.col) as usize;
                    }
                }
                self.expect(";")?;
                p.aliases.push(AliasDef { name, ty, pos, pred, pred_pos, pred_len });
            } else {
                return self.err("expected item (fn, struct, enum, const, static, type, mod, use)");
            }
            if public {
                let after = (p.fns.len(), p.structs.len(), p.enums.len(), p.consts.len(), p.statics.len(), p.aliases.len());
                let name = if after.0 > before.0 {
                    p.fns.last().map(|x| x.name.clone())
                } else if after.1 > before.1 {
                    p.structs.last().map(|x| x.name.clone())
                } else if after.2 > before.2 {
                    p.enums.last().map(|x| x.name.clone())
                } else if after.3 > before.3 {
                    p.consts.last().map(|x| x.name.clone())
                } else if after.4 > before.4 {
                    p.statics.last().map(|x| x.name.clone())
                } else {
                    p.aliases.last().map(|x| x.name.clone())
                };
                if let Some(n) = name {
                    p.public.insert(n);
                }
            }
        }
        Ok(p)
    }

    /// Список generic-параметров `<T, const N: int>`.
    fn generics(&mut self) -> R<Vec<Generic>> {
        let mut g = vec![];
        if self.eat("<") {
            loop {
                let is_const = self.eat_kw("const");
                let name = self.ident()?;
                if is_const && self.eat(":") {
                    self.ty()?;
                }
                g.push(Generic { name, is_const });
                if !self.eat(",") {
                    break;
                }
            }
            self.expect(">")?;
        }
        Ok(g)
    }

    /// Функция: параметры, результат (с именем для постусловий), `where`-контракты и тело.
    fn fn_def(&mut self, attrs: Vec<String>, pos: Pos, ext: bool) -> R<FnDef> {
        let name = self.ident()?;
        let generics = self.generics()?;
        self.expect("(")?;
        let mut params = vec![];
        while !self.eat(")") {
            let mutable = self.eat_kw("mut");
            let n = self.ident()?;
            self.expect(":")?;
            let ty = self.ty()?;
            params.push(Param { name: n, ty, mutable });
            if !self.eat(",") {
                self.expect(")")?;
                break;
            }
        }
        let mut ret_name = None;
        let ret = if self.eat("->") {
            if matches!(self.peek(), Tok::Id(_)) && matches!(self.peek_at(1), Tok::Sym(s) if *s == ":") {
                ret_name = Some(self.ident()?);
                self.expect(":")?;
            }
            Some(self.ty()?)
        } else {
            None
        };
        if ext {
            self.expect(";")?;
            return Ok(FnDef { name, generics, params, ret, body: Block { stmts: vec![], tail: None }, attrs, pos, wheres: vec![], ret_name, ext: true });
        }
        let mut wheres = vec![];
        if self.eat_kw("where") {
            let saved = self.no_struct;
            self.no_struct = true;
            loop {
                wheres.push(self.expr()?);
                if !self.eat(",") {
                    break;
                }
            }
            self.no_struct = saved;
        }
        let body = self.block()?;
        Ok(FnDef { name, generics, params, ret, body, attrs, pos, wheres, ret_name, ext: false })
    }

    /// Выражение типа: имена и пути, `[T; N]`, `&T`, `&mut T`, `&[T]`, `int<lo, hi>`.
    fn ty(&mut self) -> R<TypeExpr> {
        let pos = self.pos();
        if self.eat("&") {
            let m = self.eat_kw("mut");
            return Ok(TypeExpr::Ref(Box::new(self.ty()?), m, pos));
        }
        if self.eat("[") {
            let t = self.ty()?;
            if self.eat("]") {
                return Ok(TypeExpr::Slice(Box::new(t), pos));
            }
            self.expect(";")?;
            let n = self.bin(8)?;
            self.expect("]")?;
            return Ok(TypeExpr::Array(Box::new(t), Box::new(n), pos));
        }
        if self.eat("(") {
            self.expect(")")?;
            return Ok(TypeExpr::Unit);
        }
        let mut name = self.ident()?;
        while self.is_sym("::") && matches!(self.peek_at(1), Tok::Id(_)) {
            self.i += 1;
            name = format!("{}::{}", name, self.ident()?);
        }
        if name == "int" && self.is_sym("<") {
            self.i += 1;
            let lo = self.bin(8)?;
            self.expect(",")?;
            let hi = self.bin(8)?;
            self.expect(">")?;
            return Ok(TypeExpr::Range(Box::new(lo), Box::new(hi), pos));
        }
        let mut args = vec![];
        if self.eat("<") {
            loop {
                if matches!(self.peek(), Tok::Int(_)) || self.is_sym("-") || self.is_sym("{") {
                    args.push(TypeExpr::Const(Box::new(self.bin(8)?)));
                } else {
                    args.push(self.ty()?);
                }
                if !self.eat(",") {
                    break;
                }
            }
            self.expect(">")?;
        }
        Ok(TypeExpr::Name(name, args, pos))
    }

    /// Блок `{ операторы; хвостовое выражение }`.
    fn block(&mut self) -> R<Block> {
        self.expect("{")?;
        let saved = self.no_struct;
        self.no_struct = false;
        let mut stmts = vec![];
        let mut tail = None;
        loop {
            if self.eat("}") {
                break;
            }
            if self.eat(";") {
                continue;
            }
            if self.is_kw("let") {
                let pos = self.pos();
                self.i += 1;
                let mutable = self.eat_kw("mut");
                let name = self.ident()?;
                let ty = if self.eat(":") { Some(self.ty()?) } else { None };
                let init = if self.eat("=") { Some(self.expr()?) } else { None };
                self.expect(";")?;
                stmts.push(Stmt::Let { name, mutable, ty, init, pos });
                continue;
            }
            let e = if self.starts_blocklike() { self.primary_blocklike()? } else { self.expr()? };
            if self.eat(";") {
                stmts.push(Stmt::Expr(e));
            } else if self.is_sym("}") {
                self.i += 1;
                tail = Some(Box::new(e));
                break;
            } else if is_blocklike(&e) {
                stmts.push(Stmt::Expr(e));
            } else {
                return self.err("expected `;` or `}`");
            }
        }
        self.no_struct = saved;
        Ok(Block { stmts, tail })
    }

    /// Начинается ли выражение с блочной конструкции (`if`, `match`, `for`…), после которой `;` не нужна.
    fn starts_blocklike(&self) -> bool {
        self.is_kw("if") || self.is_kw("while") || self.is_kw("loop") || self.is_kw("for") || self.is_par_for() || self.is_kw("match") || self.is_sym("{")
    }

    /// Начинается ли с `par for`.
    fn is_par_for(&self) -> bool {
        self.is_kw("par") && matches!(self.peek_at(1), Tok::Id(x) if x == "for")
    }

    /// `if`, `while`, `loop`, `for`, `par for`, `match`, блок.
    fn primary_blocklike(&mut self) -> R<Expr> {
        let pos = self.pos();
        let k = if self.eat_kw("if") {
            return self.if_rest(pos);
        } else if self.eat_kw("while") {
            let c = self.cond_expr()?;
            let b = self.block()?;
            EK::While(Box::new(c), b)
        } else if self.eat_kw("loop") {
            EK::Loop(self.block()?)
        } else if self.is_par_for() {
            self.i += 2;
            let v = self.ident()?;
            self.expect_kw("in")?;
            let saved = self.no_struct;
            self.no_struct = true;
            let lo = self.bin(1)?;
            if self.is_sym("..=") {
                return self.err("`par for` supports only exclusive ranges `lo..hi`");
            }
            self.expect("..")?;
            let hi = self.bin(1)?;
            self.no_struct = saved;
            let b = self.block()?;
            EK::ParFor(v, Box::new(lo), Box::new(hi), b)
        } else if self.eat_kw("for") {
            let v = self.ident()?;
            self.expect_kw("in")?;
            let saved = self.no_struct;
            self.no_struct = true;
            let lo = self.bin(1)?;
            let incl = if self.eat("..=") {
                true
            } else {
                self.expect("..")?;
                false
            };
            let hi = self.bin(1)?;
            self.no_struct = saved;
            let b = self.block()?;
            EK::For(v, Box::new(lo), Box::new(hi), incl, b)
        } else if self.eat_kw("match") {
            let s = self.cond_expr()?;
            self.expect("{")?;
            let mut arms = vec![];
            while !self.eat("}") {
                let apos = self.pos();
                let pat = self.pattern()?;
                self.expect("=>")?;
                let body = if self.starts_blocklike() { self.primary_blocklike()? } else { self.expr()? };
                arms.push(Arm { pat, body, pos: apos });
                if !self.eat(",") && !self.is_sym("}") && !is_blocklike(&arms.last().unwrap().body) {
                    return self.err("expected `,` after match arm");
                }
            }
            EK::Match(Box::new(s), arms)
        } else {
            EK::Block(self.block()?)
        };
        Ok(Expr { k, pos })
    }

    /// Продолжение `if`: `else if` / `else`.
    fn if_rest(&mut self, pos: Pos) -> R<Expr> {
        let c = self.cond_expr()?;
        let t = self.block()?;
        let e = if self.eat_kw("else") {
            let p2 = self.pos();
            if self.eat_kw("if") {
                Some(Box::new(self.if_rest(p2)?))
            } else {
                let b = self.block()?;
                Some(Box::new(Expr { k: EK::Block(b), pos: p2 }))
            }
        } else {
            None
        };
        Ok(Expr { k: EK::If(Box::new(c), t, e), pos })
    }

    /// Условие без литералов структур (чтобы `{` открывал блок).
    fn cond_expr(&mut self) -> R<Expr> {
        let saved = self.no_struct;
        self.no_struct = true;
        let e = self.expr();
        self.no_struct = saved;
        e
    }

    /// Паттерн: литерал, диапазон, имя, `_`, вариант `E::V(…)`, кортеж.
    fn pattern(&mut self) -> R<Pat> {
        if self.eat_kw("true") {
            return Ok(Pat::Bool(true));
        }
        if self.eat_kw("false") {
            return Ok(Pat::Bool(false));
        }
        let neg = self.is_sym("-");
        if matches!(self.peek(), Tok::Int(_)) || (neg && matches!(self.peek_at(1), Tok::Int(_))) {
            let lo = self.pat_int()?;
            if self.eat("..=") {
                let hi = self.pat_int()?;
                return Ok(Pat::IntRange(lo, hi));
            }
            return Ok(Pat::Int(lo));
        }
        let name = self.ident_or_underscore()?;
        if name == "_" {
            return Ok(Pat::Wild);
        }
        if self.is_sym("::") {
            let mut segs = vec![name];
            while self.eat("::") {
                segs.push(self.ident()?);
            }
            let v = segs.pop().unwrap();
            let name = segs.join("::");
            let mut subs = vec![];
            if self.eat("(") {
                while !self.eat(")") {
                    subs.push(self.pattern()?);
                    if !self.eat(",") {
                        self.expect(")")?;
                        break;
                    }
                }
            }
            return Ok(Pat::Variant(name, v, subs));
        }
        Ok(Pat::Bind(name))
    }
    /// Идентификатор или `_`.
    fn ident_or_underscore(&mut self) -> R<String> {
        if let Tok::Id(s) = self.peek().clone() {
            if s == "_" || !is_reserved(&s) {
                self.i += 1;
                return Ok(s);
            }
        }
        self.err("expected pattern")
    }
    /// Целый литерал паттерна (возможно отрицательный).
    fn pat_int(&mut self) -> R<i128> {
        let neg = self.eat("-");
        if let Tok::Int(v) = self.peek().clone() {
            self.i += 1;
            return Ok(if neg { -v } else { v });
        }
        self.err("expected integer")
    }

    // ---------- expressions ----------
    /// Выражение (присваивание, затем бинарные операторы).
    pub fn expr(&mut self) -> R<Expr> {
        let pos = self.pos();
        let lhs = self.bin(1)?;
        let op: Option<(Option<&'static str>, usize)> = match self.peek() {
            Tok::Sym("=") => Some((None, 1)),
            Tok::Sym("+=") => Some((Some("+"), 1)),
            Tok::Sym("-=") => Some((Some("-"), 1)),
            Tok::Sym("*=") => Some((Some("*"), 1)),
            Tok::Sym("/=") => Some((Some("/"), 1)),
            Tok::Sym("%=") => Some((Some("%"), 1)),
            Tok::Sym("&=") => Some((Some("&"), 1)),
            Tok::Sym("|=") => Some((Some("|"), 1)),
            Tok::Sym("^=") => Some((Some("^"), 1)),
            Tok::Sym("+%=") => Some((Some("+%"), 1)),
            Tok::Sym("-%=") => Some((Some("-%"), 1)),
            Tok::Sym("*%=") => Some((Some("*%"), 1)),
            Tok::Sym("<<=") => Some((Some("<<"), 1)),
            Tok::Sym(">") if matches!(self.peek_at(1), Tok::Sym(">=")) && self.adjacent(1) => Some((Some(">>"), 2)),
            _ => None,
        };
        if let Some((o, n)) = op {
            self.i += n;
            let rhs = self.expr()?;
            return Ok(Expr { k: EK::Assign(o, Box::new(lhs), Box::new(rhs)), pos });
        }
        Ok(lhs)
    }

    /// Бинарный оператор в текущей позиции: символ, приоритет, число токенов.
    fn binop(&self) -> Option<(&'static str, u8, usize)> {
        match self.peek() {
            Tok::Sym(s) => Some(match *s {
                "||" => ("||", 1, 1),
                "&&" => ("&&", 2, 1),
                "==" => ("==", 3, 1),
                "!=" => ("!=", 3, 1),
                "<" => ("<", 3, 1),
                "<=" => ("<=", 3, 1),
                ">=" => (">=", 3, 1),
                ">" => {
                    if matches!(self.peek_at(1), Tok::Sym(">")) && self.adjacent(1) {
                        (">>", 7, 2)
                    } else if matches!(self.peek_at(1), Tok::Sym(">=")) && self.adjacent(1) {
                        return None;
                    } else {
                        (">", 3, 1)
                    }
                }
                "|" => ("|", 4, 1),
                "^" => ("^", 5, 1),
                "&" => ("&", 6, 1),
                "<<" => ("<<", 7, 1),
                "+" => ("+", 8, 1),
                "-" => ("-", 8, 1),
                "+%" => ("+%", 8, 1),
                "-%" => ("-%", 8, 1),
                "*" => ("*", 9, 1),
                "/" => ("/", 9, 1),
                "%" => ("%", 9, 1),
                "*%" => ("*%", 9, 1),
                _ => return None,
            }),
            _ => None,
        }
    }

    /// Бинарные операторы по приоритетам (climbing).
    fn bin(&mut self, min: u8) -> R<Expr> {
        let mut lhs = self.cast()?;
        while let Some((op, prec, n)) = self.binop() {
            if prec < min {
                break;
            }
            let pos = self.pos();
            self.i += n;
            let rhs = self.bin(prec + 1)?;
            lhs = Expr { k: EK::Binary(op, Box::new(lhs), Box::new(rhs)), pos };
        }
        Ok(lhs)
    }

    /// Приведение `e as T`.
    fn cast(&mut self) -> R<Expr> {
        let mut e = self.unary()?;
        while self.is_kw("as") {
            let pos = self.pos();
            self.i += 1;
            let t = self.ty()?;
            e = Expr { k: EK::Cast(Box::new(e), t), pos };
        }
        Ok(e)
    }

    /// Унарные `-`, `!`, `&`, `&mut`, `*`.
    fn unary(&mut self) -> R<Expr> {
        let pos = self.pos();
        if self.eat("-") {
            if let Tok::Int(v) = self.peek().clone() {
                self.i += 1;
                return self.postfix(Expr { k: EK::Int(-v), pos });
            }
            let e = self.unary()?;
            return Ok(Expr { k: EK::Unary("-", Box::new(e)), pos });
        }
        if self.eat("!") {
            let e = self.unary()?;
            return Ok(Expr { k: EK::Unary("!", Box::new(e)), pos });
        }
        if self.eat("*") {
            let e = self.unary()?;
            return Ok(Expr { k: EK::Deref(Box::new(e)), pos });
        }
        if self.eat("&") {
            let m = self.eat_kw("mut");
            let e = self.unary()?;
            return Ok(Expr { k: EK::AddrOf(Box::new(e), m), pos });
        }
        let p = self.primary()?;
        self.postfix(p)
    }

    /// Постфиксные операции: вызов, индекс, поле, срез `[a..b]`.
    fn postfix(&mut self, mut e: Expr) -> R<Expr> {
        loop {
            let pos = self.pos();
            if self.eat(".") {
                let f = match self.peek().clone() {
                    Tok::Int(v) => {
                        self.i += 1;
                        v.to_string()
                    }
                    _ => self.ident()?,
                };
                e = Expr { k: EK::Field(Box::new(e), f), pos };
            } else if self.is_sym("[") {
                self.i += 1;
                let saved = self.no_struct;
                self.no_struct = false;
                let lo = if self.is_sym("..") { None } else { Some(Box::new(self.expr()?)) };
                if self.eat("..") {
                    let hi = if self.is_sym("]") { None } else { Some(Box::new(self.expr()?)) };
                    self.no_struct = saved;
                    self.expect("]")?;
                    e = Expr { k: EK::Slice(Box::new(e), lo, hi), pos };
                } else {
                    self.no_struct = saved;
                    self.expect("]")?;
                    e = Expr { k: EK::Index(Box::new(e), lo.unwrap()), pos };
                }
            } else {
                return Ok(e);
            }
        }
    }

    /// Первичное выражение: литерал, путь, скобки, массив.
    fn primary(&mut self) -> R<Expr> {
        let pos = self.pos();
        match self.peek().clone() {
            Tok::Int(v) => {
                self.i += 1;
                Ok(Expr { k: EK::Int(v), pos })
            }
            Tok::Flt(v) => {
                self.i += 1;
                Ok(Expr { k: EK::Float(v), pos })
            }
            Tok::Str(s) => {
                self.i += 1;
                Ok(Expr { k: EK::Str(s), pos })
            }
            Tok::Sym("(") => {
                self.i += 1;
                if self.eat(")") {
                    return Ok(Expr { k: EK::Unit, pos });
                }
                let saved = self.no_struct;
                self.no_struct = false;
                let e = self.expr()?;
                self.no_struct = saved;
                self.expect(")")?;
                Ok(e)
            }
            Tok::Sym("[") => {
                self.i += 1;
                let saved = self.no_struct;
                self.no_struct = false;
                let r = self.array_rest(pos);
                self.no_struct = saved;
                r
            }
            Tok::Sym("{") => self.primary_blocklike(),
            Tok::Id(s) => match s.as_str() {
                "true" => {
                    self.i += 1;
                    Ok(Expr { k: EK::Bool(true), pos })
                }
                "false" => {
                    self.i += 1;
                    Ok(Expr { k: EK::Bool(false), pos })
                }
                "if" | "while" | "loop" | "for" | "match" => self.primary_blocklike(),
                "par" if self.is_par_for() => self.primary_blocklike(),
                "return" => {
                    self.i += 1;
                    let v = if self.is_sym(";") || self.is_sym("}") { None } else { Some(Box::new(self.expr()?)) };
                    Ok(Expr { k: EK::Return(v), pos })
                }
                "break" => {
                    self.i += 1;
                    Ok(Expr { k: EK::Break, pos })
                }
                "continue" => {
                    self.i += 1;
                    Ok(Expr { k: EK::Continue, pos })
                }
                _ => self.path_expr(pos),
            },
            _ => self.err("expected expression"),
        }
    }

    /// Массив `[a, b]` или `[x; N]`.
    fn array_rest(&mut self, pos: Pos) -> R<Expr> {
        if self.eat("]") {
            return self.err("empty array literals are not supported");
        }
        let first = self.expr()?;
        if self.eat(";") {
            let n = self.expr()?;
            self.expect("]")?;
            return Ok(Expr { k: EK::ArrayRepeat(Box::new(first), Box::new(n)), pos });
        }
        let mut v = vec![first];
        while self.eat(",") {
            if self.is_sym("]") {
                break;
            }
            v.push(self.expr()?);
        }
        self.expect("]")?;
        Ok(Expr { k: EK::ArrayLit(v), pos })
    }

    /// Путь `a::b::c`, вызов, литерал структуры или варианта enum.
    fn path_expr(&mut self, pos: Pos) -> R<Expr> {
        let mut path = vec![self.ident()?];
        let mut targs = vec![];
        while self.eat("::") {
            if self.eat("<") {
                loop {
                    targs.push(self.ty()?);
                    if !self.eat(",") {
                        break;
                    }
                }
                self.expect(">")?;
            } else {
                path.push(self.ident()?);
            }
        }
        if self.eat("(") {
            let saved = self.no_struct;
            self.no_struct = false;
            let mut args = vec![];
            while !self.eat(")") {
                args.push(self.expr()?);
                if !self.eat(",") {
                    self.expect(")")?;
                    break;
                }
            }
            self.no_struct = saved;
            return Ok(Expr { k: EK::Call(path, targs, args), pos });
        }
        let last_upper = path.last().unwrap().chars().next().map_or(false, |c| c.is_ascii_uppercase());
        let upper = last_upper
            && (path.len() == 1
                || (matches!(self.peek_at(1), Tok::Id(_)) && matches!(self.peek_at(2), Tok::Sym(s) if *s == ":")
                    || matches!(self.peek_at(1), Tok::Sym(s) if *s == "}")));
        if upper && self.is_sym("{") && !self.no_struct {
            self.i += 1;
            let mut fields = vec![];
            while !self.eat("}") {
                let f = self.ident()?;
                self.expect(":")?;
                let v = self.expr()?;
                fields.push((f, v));
                if !self.eat(",") {
                    self.expect("}")?;
                    break;
                }
            }
            return Ok(Expr { k: EK::StructLit(path.join("::"), targs, fields), pos });
        }
        Ok(Expr { k: EK::Path(path), pos })
    }
}

/// Зарезервированное слово (не может быть именем).
fn is_reserved(s: &str) -> bool {
    matches!(
        s,
        "fn" | "extern" | "struct" | "enum" | "const" | "static" | "mut" | "let" | "if" | "else" | "while" | "loop" | "for" | "in" | "match"
            | "return" | "break" | "continue" | "as" | "true" | "false" | "type" | "mod" | "use" | "pub" | "where"
    )
}

/// Блочное ли выражение (для правила про `;`).
fn is_blocklike(e: &Expr) -> bool {
    matches!(e.k, EK::If(..) | EK::While(..) | EK::Loop(..) | EK::For(..) | EK::ParFor(..) | EK::Match(..) | EK::Block(..))
}
