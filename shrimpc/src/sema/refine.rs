//! Уточнённые типы: разбор `where`-предиката алиаса в интервал, проверка всех `const`
//! и алиасов заранее (даже неиспользуемых) и сообщения вида «0 is not a Port».

use crate::prelude::*;

impl Compiler {
    /// Предикат `type T = U where ...` над `self` -> интервал.
    pub(crate) fn refine_interval(&mut self, p: &Expr, rg: Rg, tname: &str) -> R<Rg> {
        let is_self = |e: &Expr| matches!(&e.k, EK::Path(x) if x.len() == 1 && x[0] == "self");
        match &p.k {
            EK::Binary("&&", l, r) => {
                let a = self.refine_interval(l, rg, tname)?;
                self.refine_interval(r, a, tname)
            }
            EK::Binary(op @ ("<" | "<=" | ">" | ">=" | "==" | "!="), l, r) => {
                let empty = |lo: i128, hi: i128| -> R<Rg> {
                    if lo > hi {
                        err(p.pos, format!("the predicate of `{}` is unsatisfiable: no value is left in [{}, {}]\n= label: this leaves an empty set", tname, lo, hi))
                    } else {
                        Ok((lo, hi))
                    }
                };
                let (c, op2) = if is_self(l) {
                    (self.ceval(r, &HashMap::new())?, *op)
                } else if is_self(r) {
                    let f = match *op {
                        "<" => ">",
                        "<=" => ">=",
                        ">" => "<",
                        ">=" => "<=",
                        o => o,
                    };
                    (self.ceval(l, &HashMap::new())?, f)
                } else {
                    return err(p.pos, "a type predicate must compare `self` with a constant\n= help: relations between several values belong in a function contract: `fn f(a: i32, b: i32) where a < b`");
                };
                match op2 {
                    "<" => empty(rg.0, rg.1.min(c - 1)),
                    "<=" => empty(rg.0, rg.1.min(c)),
                    ">" => empty(rg.0.max(c + 1), rg.1),
                    ">=" => empty(rg.0.max(c), rg.1),
                    "==" => empty(rg.0.max(c), rg.1.min(c)),
                    _ => {
                        if c == rg.0 {
                            empty(rg.0 + 1, rg.1)
                        } else if c == rg.1 {
                            empty(rg.0, rg.1 - 1)
                        } else if c < rg.0 || c > rg.1 {
                            Ok(rg)
                        } else {
                            err(p.pos, format!("`self != {}` is not an interval: it removes a value from the middle of [{}, {}]\n= help: split it with `self >= {}` or use a function contract", c, rg.0, rg.1, c + 1))
                        }
                    }
                }
            }
            _ => err(p.pos, "a type predicate must be a comparison of `self` with a constant, or several joined with `&&`\n= example: type Port = u16 where self >= 1 && self <= 65535;"),
        }
    }

    /// Все `const` проверяются, даже неиспользуемые: значение должно попадать в объявленный тип.
    pub(crate) fn check_consts(&mut self) -> R<()> {
        // уточнённые типы проверяются сразу, даже если не используются
        let mut anames: Vec<String> = self.aliases.keys().cloned().collect();
        anames.sort();
        for n in anames {
            let te = TypeExpr::Name(n, vec![], Pos::default());
            self.resolve(&te, &HashMap::new(), false)?;
        }
        let mut names: Vec<String> = self.consts.keys().cloned().collect();
        names.sort();
        for n in names {
            let k = self.consts[&n].clone();
            let t = self.resolve(&k.ty, &HashMap::new(), false)?;
            if let Ty::Int(lo, hi) = t {
                self.const_stack = vec![n.clone()];
                let v = self.ceval(&k.val, &HashMap::new());
                self.const_stack.clear();
                let v = v?;
                if v < lo || v > hi {
                    if let Some(m) = self.refine_msg(v, (lo, hi), "value") {
                        return err(k.val.pos, m);
                    }
                    return err(k.val.pos, format!("constant {} is out of range [{}, {}] of `{}`\n= label: {} is not in [{}, {}]\n= fix: use a value between {} and {}", v, lo, hi, t.name(), v, lo, hi, lo, hi));
                }
            }
        }
        Ok(())
    }

    /// Если `t` получен из `type T = U where ...`: сообщение вида «0 is not a Port» с подсветкой предиката.
    pub fn refine_msg(&self, c: i128, t: Rg, what: &str) -> Option<String> {
        let ad = self.refined.get(&t)?;
        let near = if c < t.0 { t.0 } else { t.1 };
        let kind = if c < t.0 { "at least" } else { "at most" };
        Some(format!(
            "{} is not a {}\n= label: {} `{}` violates the predicate of `{}`\n= at {}:{}+{} `{}` requires this\n= fix: {} {}",
            c,
            ad.name,
            what,
            c,
            ad.name,
            ad.pred_pos.line,
            ad.pred_pos.col,
            ad.pred_len.max(1),
            ad.name,
            kind,
            near
        ))
    }
}
