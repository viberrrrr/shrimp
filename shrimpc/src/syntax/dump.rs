//! Канонический текстовый дамп AST: служебный формат для сверки самохост-парсера (`selfhost/parser.shr`)
//! с этим. Один узел на строку, вложенность — отступ в два пробела, позиции — ` @строка:столбец`.
//! Формат описан в `selfhost/README.md`; менять его надо в обеих реализациях сразу.

use crate::syntax::ast::*;
use std::fmt::Write;

fn ind(out: &mut String, d: usize) {
    for _ in 0..d {
        out.push_str("  ");
    }
}

fn line(out: &mut String, d: usize, s: &str) {
    ind(out, d);
    out.push_str(s);
    out.push('\n');
}

fn at(p: Pos) -> String {
    format!(" @{}:{}", p.line, p.col)
}

fn b(v: bool) -> u8 {
    v as u8
}

pub fn program(out: &mut String, p: &Program, d: usize) {
    let is_pub = |n: &str| b(p.public.contains(n));
    for m in &p.mods {
        line(out, d, &format!("mod {} pub={} ext={}{}", m.name, is_pub(&m.name), b(m.external), at(m.pos)));
        program(out, &m.prog, d + 1);
    }
    for u in &p.uses {
        line(out, d, &format!("use {} as {} glob={} pub={}{}", u.path.join("::"), u.alias, b(u.glob), b(u.public), at(u.pos)));
    }
    for f in &p.fns {
        line(out, d, &format!("fn {} ext={} pub={}{} attrs={} ret_name={}", f.name, b(f.ext), is_pub(&f.name), at(f.pos), f.attrs.join(","), f.ret_name.clone().unwrap_or_default()));
        generics(out, &f.generics, d + 1);
        for pa in &f.params {
            line(out, d + 1, &format!("param {} mut={}", pa.name, b(pa.mutable)));
            ty(out, &pa.ty, d + 2);
        }
        line(out, d + 1, "ret");
        if let Some(t) = &f.ret {
            ty(out, t, d + 2);
        }
        line(out, d + 1, "where");
        for w in &f.wheres {
            expr(out, w, d + 2);
        }
        line(out, d + 1, "body");
        block(out, &f.body, d + 2);
    }
    for s in &p.structs {
        line(out, d, &format!("struct {} pub={}{}", s.name, is_pub(&s.name), at(s.pos)));
        generics(out, &s.generics, d + 1);
        for (n, t) in &s.fields {
            line(out, d + 1, &format!("field {}", n));
            ty(out, t, d + 2);
        }
    }
    for e in &p.enums {
        line(out, d, &format!("enum {} pub={}{}", e.name, is_pub(&e.name), at(e.pos)));
        generics(out, &e.generics, d + 1);
        for (n, ts) in &e.variants {
            line(out, d + 1, &format!("variant {}", n));
            for t in ts {
                ty(out, t, d + 2);
            }
        }
    }
    for c in &p.consts {
        line(out, d, &format!("const {} pub={}{}", c.name, is_pub(&c.name), at(c.pos)));
        ty(out, &c.ty, d + 1);
        expr(out, &c.val, d + 1);
    }
    for s in &p.statics {
        line(out, d, &format!("static {} pub={}{}", s.name, is_pub(&s.name), at(s.pos)));
        ty(out, &s.ty, d + 1);
    }
    for a in &p.aliases {
        line(out, d, &format!("type {} pub={}{} pred_pos={}:{} pred_len={}", a.name, is_pub(&a.name), at(a.pos), a.pred_pos.line, a.pred_pos.col, a.pred_len));
        ty(out, &a.ty, d + 1);
        line(out, d + 1, "pred");
        if let Some(e) = &a.pred {
            expr(out, e, d + 2);
        }
    }
}

fn generics(out: &mut String, g: &[Generic], d: usize) {
    for x in g {
        line(out, d, &format!("gen {} const={}", x.name, b(x.is_const)));
    }
}

fn ty(out: &mut String, t: &TypeExpr, d: usize) {
    match t {
        TypeExpr::Name(n, args, p) => {
            line(out, d, &format!("tname {}{}", n, at(*p)));
            for a in args {
                ty(out, a, d + 1);
            }
        }
        TypeExpr::Array(e, n, p) => {
            line(out, d, &format!("tarray{}", at(*p)));
            ty(out, e, d + 1);
            expr(out, n, d + 1);
        }
        TypeExpr::Ref(t, m, p) => {
            line(out, d, &format!("tref mut={}{}", b(*m), at(*p)));
            ty(out, t, d + 1);
        }
        TypeExpr::Unit => line(out, d, "tunit"),
        TypeExpr::Slice(t, p) => {
            line(out, d, &format!("tslice{}", at(*p)));
            ty(out, t, d + 1);
        }
        TypeExpr::Range(lo, hi, p) => {
            line(out, d, &format!("trange{}", at(*p)));
            expr(out, lo, d + 1);
            expr(out, hi, d + 1);
        }
        TypeExpr::Const(e) => {
            line(out, d, "tconst");
            expr(out, e, d + 1);
        }
    }
}

fn block(out: &mut String, bl: &Block, d: usize) {
    line(out, d, "block");
    for s in &bl.stmts {
        match s {
            Stmt::Let { name, mutable, ty: t, init, pos } => {
                line(out, d + 1, &format!("let {} mut={}{}", name, b(*mutable), at(*pos)));
                match t {
                    Some(t) => ty(out, t, d + 2),
                    None => line(out, d + 2, "none"),
                }
                match init {
                    Some(e) => expr(out, e, d + 2),
                    None => line(out, d + 2, "none"),
                }
            }
            Stmt::Expr(e) => expr(out, e, d + 1),
        }
    }
    if let Some(t) = &bl.tail {
        line(out, d + 1, "tail");
        expr(out, t, d + 2);
    }
}

fn opt_expr(out: &mut String, e: &Option<Box<Expr>>, d: usize) {
    match e {
        Some(e) => expr(out, e, d),
        None => line(out, d, "none"),
    }
}

fn pat(out: &mut String, p: &Pat, d: usize) {
    match p {
        Pat::Wild => line(out, d, "pwild"),
        Pat::Bind(n) => line(out, d, &format!("pbind {}", n)),
        Pat::Int(v) => line(out, d, &format!("pint {}", v)),
        Pat::IntRange(a, c) => line(out, d, &format!("prange {} {}", a, c)),
        Pat::Bool(v) => line(out, d, &format!("pbool {}", v)),
        Pat::Variant(e, v, subs) => {
            line(out, d, &format!("pvariant {} {}", e, v));
            for s in subs {
                pat(out, s, d + 1);
            }
        }
    }
}

pub fn expr(out: &mut String, e: &Expr, d: usize) {
    let p = at(e.pos);
    match &e.k {
        EK::Int(v) => line(out, d, &format!("int {}{}", v, p)),
        EK::Float(v) => line(out, d, &format!("float {}{}", v, p)),
        EK::Bool(v) => line(out, d, &format!("bool {}{}", v, p)),
        EK::Str(s) => line(out, d, &format!("str {}{}", s, p)),
        EK::Unit => line(out, d, &format!("unit{}", p)),
        EK::Path(v) => line(out, d, &format!("path {}{}", v.join("::"), p)),
        EK::Unary(op, x) => {
            line(out, d, &format!("unary {}{}", op, p));
            expr(out, x, d + 1);
        }
        EK::Binary(op, l, r) => {
            line(out, d, &format!("binary {}{}", op, p));
            expr(out, l, d + 1);
            expr(out, r, d + 1);
        }
        EK::Assign(op, l, r) => {
            line(out, d, &format!("assign {}={}", op.unwrap_or(""), p));
            expr(out, l, d + 1);
            expr(out, r, d + 1);
        }
        EK::Call(path, targs, args) => {
            line(out, d, &format!("call {}{}", path.join("::"), p));
            line(out, d + 1, "targs");
            for t in targs {
                ty(out, t, d + 2);
            }
            line(out, d + 1, "args");
            for a in args {
                expr(out, a, d + 2);
            }
        }
        EK::Field(x, f) => {
            line(out, d, &format!("field {}{}", f, p));
            expr(out, x, d + 1);
        }
        EK::Index(x, i) => {
            line(out, d, &format!("index{}", p));
            expr(out, x, d + 1);
            expr(out, i, d + 1);
        }
        EK::Slice(x, lo, hi) => {
            line(out, d, &format!("slice{}", p));
            expr(out, x, d + 1);
            opt_expr(out, lo, d + 1);
            opt_expr(out, hi, d + 1);
        }
        EK::Deref(x) => {
            line(out, d, &format!("deref{}", p));
            expr(out, x, d + 1);
        }
        EK::AddrOf(x, m) => {
            line(out, d, &format!("addrof mut={}{}", b(*m), p));
            expr(out, x, d + 1);
        }
        EK::StructLit(n, targs, fields) => {
            line(out, d, &format!("structlit {}{}", n, p));
            line(out, d + 1, "targs");
            for t in targs {
                ty(out, t, d + 2);
            }
            line(out, d + 1, "fields");
            for (f, v) in fields {
                line(out, d + 2, &format!("finit {}", f));
                expr(out, v, d + 3);
            }
        }
        EK::ArrayLit(v) => {
            line(out, d, &format!("arraylit{}", p));
            for x in v {
                expr(out, x, d + 1);
            }
        }
        EK::ArrayRepeat(x, n) => {
            line(out, d, &format!("arrayrepeat{}", p));
            expr(out, x, d + 1);
            expr(out, n, d + 1);
        }
        EK::If(c, t, el) => {
            line(out, d, &format!("if{}", p));
            expr(out, c, d + 1);
            block(out, t, d + 1);
            opt_expr(out, el, d + 1);
        }
        EK::Match(s, arms) => {
            line(out, d, &format!("match{}", p));
            expr(out, s, d + 1);
            for a in arms {
                line(out, d + 1, &format!("arm{}", at(a.pos)));
                pat(out, &a.pat, d + 2);
                expr(out, &a.body, d + 2);
            }
        }
        EK::Block(bl) => {
            line(out, d, &format!("blockexpr{}", p));
            block(out, bl, d + 1);
        }
        EK::While(c, bl) => {
            line(out, d, &format!("while{}", p));
            expr(out, c, d + 1);
            block(out, bl, d + 1);
        }
        EK::Loop(bl) => {
            line(out, d, &format!("loop{}", p));
            block(out, bl, d + 1);
        }
        EK::For(v, lo, hi, incl, bl) => {
            line(out, d, &format!("for {} incl={}{}", v, b(*incl), p));
            expr(out, lo, d + 1);
            expr(out, hi, d + 1);
            block(out, bl, d + 1);
        }
        EK::ParFor(v, lo, hi, bl) => {
            line(out, d, &format!("parfor {}{}", v, p));
            expr(out, lo, d + 1);
            expr(out, hi, d + 1);
            block(out, bl, d + 1);
        }
        EK::Break => line(out, d, &format!("break{}", p)),
        EK::Continue => line(out, d, &format!("continue{}", p)),
        EK::Return(x) => {
            line(out, d, &format!("return{}", p));
            opt_expr(out, x, d + 1);
        }
        EK::Cast(x, t) => {
            line(out, d, &format!("cast{}", p));
            expr(out, x, d + 1);
            ty(out, t, d + 1);
        }
    }
}

/// Дамп всей программы одной строкой.
pub fn dump(p: &Program) -> String {
    let mut s = String::new();
    program(&mut s, p, 0);
    let _ = write!(s, "");
    s
}
