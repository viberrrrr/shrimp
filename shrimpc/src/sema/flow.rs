//! Простые синтаксические анализы потока: какие переменные присваиваются внутри выражения.
//! Нужны циклам (чтобы забыть устаревшие диапазоны) и `par for`.

use crate::prelude::*;

/// Имя корневой переменной места (`a` для `a[i].f`), если оно есть.
pub fn root_name(e: &Expr) -> Option<String> {
    match &e.k {
        EK::Path(p) if p.len() == 1 => Some(p[0].clone()),
        EK::Field(x, _) | EK::Index(x, _) | EK::Deref(x) => root_name(x),
        _ => None,
    }
}

/// Обходит выражение сверху вниз, вызывая `f` для каждого вложенного выражения (включая само).
pub fn visit(e: &Expr, f: &mut dyn FnMut(&Expr)) {
    f(e);
    let blk = |b: &Block, f: &mut dyn FnMut(&Expr)| {
        for s in &b.stmts {
            match s {
                Stmt::Let { init: Some(x), .. } => visit(x, f),
                Stmt::Expr(x) => visit(x, f),
                _ => {}
            }
        }
        if let Some(t) = &b.tail {
            visit(t, f);
        }
    };
    match &e.k {
        EK::Assign(_, a, b) | EK::Binary(_, a, b) | EK::Index(a, b) | EK::ArrayRepeat(a, b) => {
            visit(a, f);
            visit(b, f);
        }
        EK::Unary(_, x) | EK::Deref(x) | EK::Field(x, _) | EK::Cast(x, _) | EK::AddrOf(x, _) => visit(x, f),
        EK::Slice(a, lo, hi) => {
            visit(a, f);
            for x in [lo, hi].into_iter().flatten() {
                visit(x, f);
            }
        }
        EK::Call(_, _, args) | EK::ArrayLit(args) => args.iter().for_each(|a| visit(a, f)),
        EK::StructLit(_, _, fs) => fs.iter().for_each(|(_, a)| visit(a, f)),
        EK::If(c, t, el) => {
            visit(c, f);
            blk(t, f);
            if let Some(x) = el {
                visit(x, f);
            }
        }
        EK::Match(s, arms) => {
            visit(s, f);
            arms.iter().for_each(|a| visit(&a.body, f));
        }
        EK::Block(b) | EK::Loop(b) => blk(b, f),
        EK::While(c, b) => {
            visit(c, f);
            blk(b, f);
        }
        EK::ParFor(_, lo, hi, b) | EK::For(_, lo, hi, _, b) => {
            visit(lo, f);
            visit(hi, f);
            blk(b, f);
        }
        EK::Return(Some(x)) => visit(x, f),
        _ => {}
    }
}

/// Может ли выражение изменить переменную `name`: взять `&mut name` или передать её в вызов по имени
/// (так передаются `&mut`-параметры).
pub fn may_mutate(e: &Expr, name: &str) -> bool {
    let mut hit = false;
    visit(e, &mut |x| match &x.k {
        EK::AddrOf(inner, true) if root_name(inner).as_deref() == Some(name) => hit = true,
        EK::Call(_, _, args) => {
            if args.iter().any(|a| matches!(&a.k, EK::Path(p) if p.len() == 1 && p[0] == name)) {
                hit = true;
            }
        }
        _ => {}
    });
    hit
}

/// Собирает имена переменных, которым присваивают внутри блока.
pub fn assigned_in_block(b: &Block, out: &mut HashSet<String>) {
    for s in &b.stmts {
        match s {
            Stmt::Let { init: Some(e), .. } => assigned_in(e, out),
            Stmt::Expr(e) => assigned_in(e, out),
            _ => {}
        }
    }
    if let Some(t) = &b.tail {
        assigned_in(t, out);
    }
}

/// Собирает имена переменных, которым присваивают (или берут `&mut`) внутри выражения; циклы «забывают» их диапазоны.
pub fn assigned_in(e: &Expr, out: &mut HashSet<String>) {
    match &e.k {
        EK::Assign(_, l, r) => {
            if let Some(n) = root_name(l) {
                out.insert(n);
            }
            assigned_in(l, out);
            assigned_in(r, out);
        }
        EK::AddrOf(x, m) => {
            if *m {
                if let Some(n) = root_name(x) {
                    out.insert(n);
                }
            }
            assigned_in(x, out);
        }
        EK::Slice(a, lo, hi) => {
            assigned_in(a, out);
            if let Some(x) = lo {
                assigned_in(x, out);
            }
            if let Some(x) = hi {
                assigned_in(x, out);
            }
        }
        EK::Unary(_, x) | EK::Deref(x) | EK::Field(x, _) | EK::Cast(x, _) => assigned_in(x, out),
        EK::Binary(_, a, b) | EK::Index(a, b) | EK::ArrayRepeat(a, b) => {
            assigned_in(a, out);
            assigned_in(b, out);
        }
        EK::Call(_, _, args) | EK::ArrayLit(args) => args.iter().for_each(|a| assigned_in(a, out)),
        EK::StructLit(_, _, fs) => fs.iter().for_each(|(_, a)| assigned_in(a, out)),
        EK::If(c, t, e) => {
            assigned_in(c, out);
            assigned_in_block(t, out);
            if let Some(e) = e {
                assigned_in(e, out);
            }
        }
        EK::Match(s, arms) => {
            assigned_in(s, out);
            arms.iter().for_each(|a| assigned_in(&a.body, out));
        }
        EK::Block(b) | EK::Loop(b) => assigned_in_block(b, out),
        EK::While(c, b) => {
            assigned_in(c, out);
            assigned_in_block(b, out);
        }
        EK::ParFor(_, lo, hi, b) | EK::For(_, lo, hi, _, b) => {
            assigned_in(lo, out);
            assigned_in(hi, out);
            assigned_in_block(b, out);
        }
        EK::Return(Some(x)) => assigned_in(x, out),
        _ => {}
    }
}
