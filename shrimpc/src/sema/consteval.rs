//! Вычисление константных выражений (`const`, размеры массивов, аргументы const-generic).

use crate::prelude::*;

impl Compiler {
    /// Помечает константу как «вычисляется сейчас»; повторный вход означает циклическую зависимость.
    fn enter_const(&mut self, name: &str, pos: Pos) -> R<()> {
        if let Some(i) = self.const_stack.iter().position(|n| n == name) {
            let mut cycle: Vec<&str> = self.const_stack[i..].iter().map(|s| s.as_str()).collect();
            cycle.push(name);
            return err(pos, format!("constant `{}` depends on itself\n= label: cyclic definition: {}\n= help: a `const` cannot be defined through its own value", name, cycle.join(" -> ")));
        }
        self.const_stack.push(name.to_string());
        Ok(())
    }

    /// Вычисляет целочисленное константное выражение (литералы, `const`, арифметика, сравнения, const-generic параметры из `b`).
    pub fn ceval(&mut self, e: &Expr, b: &Bind) -> R<i128> {
        match &e.k {
            EK::Int(v) => Ok(*v),
            EK::Bool(v) => Ok(*v as i128),
            EK::Path(p) if p.len() == 1 => {
                if let Some(Ty::Const(v)) = b.get(&p[0]) {
                    return Ok(*v);
                }
                if let Some(k) = self.consts.get(&p[0]).cloned() {
                    self.enter_const(&p[0], e.pos)?;
                    let r = self.ceval(&k.val, &HashMap::new());
                    self.const_stack.pop();
                    return r;
                }
                err(e.pos, format!("`{}` is not a compile-time constant", p[0]))
            }
            EK::Unary("-", x) => Ok(-self.ceval(x, b)?),
            EK::Cast(x, _) => self.ceval(x, b),
            EK::Binary(op, l, r) => {
                let (x, y) = (self.ceval(l, b)?, self.ceval(r, b)?);
                let res = match *op {
                    "+" => x.checked_add(y),
                    "-" => x.checked_sub(y),
                    "*" => x.checked_mul(y),
                    "/" => {
                        if y == 0 {
                            return err(e.pos, "division by zero in constant");
                        }
                        x.checked_div(y)
                    }
                    "%" => {
                        if y == 0 {
                            return err(e.pos, "division by zero in constant");
                        }
                        x.checked_rem(y)
                    }
                    "<<" => {
                        if (0..100).contains(&y) {
                            x.checked_mul(1i128 << y)
                        } else {
                            None
                        }
                    }
                    ">>" => {
                        if (0..127).contains(&y) {
                            Some(x >> y)
                        } else {
                            None
                        }
                    }
                    "&" => Some(x & y),
                    "|" => Some(x | y),
                    "^" => Some(x ^ y),
                    _ => None,
                };
                match res {
                    Some(v) => Ok(v),
                    None => err(e.pos, "constant expression overflow or unsupported operator"),
                }
            }
            _ => err(e.pos, "expected a compile-time constant expression"),
        }
    }

    /// Вычисляет константу типа `f64` (для `const X: f64 = …`).
    pub fn ceval_f(&mut self, e: &Expr) -> R<f64> {
        match &e.k {
            EK::Float(v) => Ok(*v),
            EK::Unary("-", x) => Ok(-self.ceval_f(x)?),
            EK::Path(p) if p.len() == 1 => {
                if let Some(k) = self.consts.get(&p[0]).cloned() {
                    self.enter_const(&p[0], e.pos)?;
                    let r = self.ceval_f(&k.val);
                    self.const_stack.pop();
                    return r;
                }
                err(e.pos, "not a float constant")
            }
            EK::Binary(op, l, r) => {
                let (x, y) = (self.ceval_f(l)?, self.ceval_f(r)?);
                match *op {
                    "+" => Ok(x + y),
                    "-" => Ok(x - y),
                    "*" => Ok(x * y),
                    "/" => Ok(x / y),
                    _ => err(e.pos, "unsupported float constant operator"),
                }
            }
            _ => err(e.pos, "expected a float constant expression"),
        }
    }
}
