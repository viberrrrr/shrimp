//! Контракты (`where` на функциях): чистые синтаксические помощники — разбор условия на
//! конъюнкты, подстановка аргументов вместо параметров, проверка чистоты выражения.
//! Доказательство и вставка проверок находятся в `typeck::items::contracts`.

use crate::prelude::*;

// ============================================================== контракты
/// Печатает выражение контракта в исходном виде (для сообщений об ошибках).
pub fn show(e: &Expr) -> String {
    match &e.k {
        EK::Int(v) => v.to_string(),
        EK::Bool(b) => b.to_string(),
        EK::Float(f) => f.to_string(),
        EK::Path(p) => p.join("::").replace('.', "::"),
        EK::Unary(op, x) => format!("{}{}", op, show(x)),
        EK::Binary(op, a, b) => format!("{} {} {}", show(a), op, show(b)),
        EK::Call(p, _, a) => format!("{}({})", p.join("::"), a.iter().map(show).collect::<Vec<_>>().join(", ")),
        EK::Field(x, f) => format!("{}.{}", show(x), f),
        EK::Index(x, i) => format!("{}[{}]", show(x), show(i)),
        EK::Deref(x) => format!("*{}", show(x)),
        EK::Cast(x, _) => format!("{} as _", show(x)),
        _ => "…".into(),
    }
}

/// Позиция самого левого символа выражения: туда указывает подчёркивание в диагностике.
pub fn leftmost(e: &Expr) -> Pos {
    match &e.k {
        EK::Binary(_, a, _) | EK::Index(a, _) | EK::Field(a, _) | EK::Cast(a, _) => leftmost(a),
        _ => e.pos,
    }
}

/// Раскладывает `a && b && c` в список конъюнктов: каждый доказывается отдельно.
pub fn split_and(e: &Expr, out: &mut Vec<Expr>) {
    if let EK::Binary("&&", a, b) = &e.k {
        split_and(a, out);
        split_and(b, out);
    } else {
        out.push(e.clone());
    }
}

/// Упоминается ли имя `n` в выражении (например, `mut`-параметр в контракте запрещён).
pub fn mentions(e: &Expr, n: &str) -> bool {
    match &e.k {
        EK::Path(p) => p.len() == 1 && p[0] == n,
        EK::Unary(_, x) | EK::Deref(x) | EK::Field(x, _) | EK::Cast(x, _) | EK::AddrOf(x, _) => mentions(x, n),
        EK::Binary(_, a, b) | EK::Index(a, b) => mentions(a, n) || mentions(b, n),
        EK::Call(_, _, a) => a.iter().any(|x| mentions(x, n)),
        _ => false,
    }
}

/// Выражение без вызовов и побочных эффектов: только такие допустимы в контракте.
pub fn is_pure(e: &Expr) -> bool {
    match &e.k {
        EK::Int(_) | EK::Bool(_) | EK::Float(_) | EK::Path(_) => true,
        EK::Unary(_, x) | EK::Deref(x) | EK::Field(x, _) | EK::Cast(x, _) => is_pure(x),
        EK::Binary(_, a, b) | EK::Index(a, b) => is_pure(a) && is_pure(b),
        _ => false,
    }
}

/// Подставляет вместо имён параметров выражения-аргументы вызова (контракт «переезжает» в точку вызова).
pub fn subst(e: &Expr, m: &HashMap<String, Expr>) -> Expr {
    let k = match &e.k {
        EK::Path(p) if p.len() == 1 && m.contains_key(&p[0]) => return Expr { k: m[&p[0]].k.clone(), pos: e.pos },
        EK::Deref(x) => {
            if let EK::Path(p) = &x.k {
                if p.len() == 1 && m.contains_key(&p[0]) {
                    return Expr { k: m[&p[0]].k.clone(), pos: e.pos };
                }
            }
            EK::Deref(Box::new(subst(x, m)))
        }
        EK::Unary(o, x) => EK::Unary(o, Box::new(subst(x, m))),
        EK::Binary(o, a, b) => EK::Binary(o, Box::new(subst(a, m)), Box::new(subst(b, m))),
        EK::Index(a, b) => EK::Index(Box::new(subst(a, m)), Box::new(subst(b, m))),
        EK::Field(x, f) => EK::Field(Box::new(subst(x, m)), f.clone()),
        EK::Cast(x, t) => EK::Cast(Box::new(subst(x, m)), t.clone()),
        EK::Call(p, t, a) => EK::Call(p.clone(), t.clone(), a.iter().map(|x| subst(x, m)).collect()),
        other => other.clone(),
    };
    Expr { k, pos: e.pos }
}

impl Compiler {
    /// Делит `where` функции на предусловия (не упоминают результат), постусловия и имя результата.
    pub(crate) fn contract_parts(def: &FnDef) -> (Vec<Expr>, Vec<Expr>, String) {
        let rn = def.ret_name.clone().unwrap_or_else(|| "result".to_string());
        let (mut pre, mut post) = (vec![], vec![]);
        for w in &def.wheres {
            let mut cs = vec![];
            split_and(w, &mut cs);
            for c in cs {
                if mentions(&c, &rn) {
                    post.push(c);
                } else {
                    pre.push(c);
                }
            }
        }
        (pre, post, rn)
    }
}
