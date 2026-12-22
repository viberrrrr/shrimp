//! Контракты в кодогенерации: доказательство предусловий на вызове, принятие постусловий
//! как фактов о результате, проверка постусловий на каждом `return`.

use crate::prelude::*;

impl Compiler {
    /// параметр -> выражение в области вызывающего (чистое выражение подставляется, иное привязывается к временной переменной)
    pub(crate) fn contract_map(&mut self, def: &FnDef, args: &[Expr], cargs: &[V], ptys: &[Ty], pos: Pos) -> R<HashMap<String, Expr>> {
        let mut m = HashMap::new();
        for (i, p) in def.params.iter().enumerate() {
            let a = &args[i];
            if let EK::AddrOf(inner, _) = &a.k {
                m.insert(p.name.clone(), (**inner).clone());
            } else if is_pure(a) {
                m.insert(p.name.clone(), a.clone());
            } else {
                match &ptys[i] {
                    Ty::Int(..) | Ty::Bool | Ty::F64 => {
                        let nm = format!("$arg{}", i);
                        let rg = cargs[i].ty.range();
                        self.add_var(&nm, Kind::Ssa(cargs[i].clone()), ptys[i].clone(), false, rg);
                        m.insert(p.name.clone(), Expr { k: EK::Path(vec![nm]), pos: a.pos });
                    }
                    _ => {
                        return err(pos, format!("the contract of `{}` refers to parameter `{}`, but the argument is not a plain variable\n= fix: bind it first: `let tmp = ...;` and pass `tmp`", def.name, p.name));
                    }
                }
            }
        }
        Ok(m)
    }

    /// Предусловия на вызове: доказано — проверки нет; заведомо ложно — ошибка; иначе проверка при выполнении (ловушка 6).
    pub fn call_pre(&mut self, def: &FnDef, name: &str, args: &[Expr], cargs: &[V], ptys: &[Ty], pos: Pos) -> R<()> {
        let (pre, _, _) = Self::contract_parts(def);
        if pre.is_empty() {
            return Ok(());
        }
        self.push_scope();
        let m = self.contract_map(def, args, cargs, ptys, pos)?;
        for c in &pre {
            let sc = subst(c, &m);
            let (d, v, facts) = self.prove(&sc)?;
            match d {
                Some(true) => self.stats.contracts_proven += 1,
                Some(false) => {
                    let lp = leftmost(c);
                    return err(
                        pos,
                        format!(
                            "precondition of `{}` is never satisfied here: `{}`\n= label: this call always violates `{}`\n= at {}:{} required by `{}`\n= help: change the argument, or relax the `where` clause",
                            name,
                            show(c),
                            show(&sc),
                            lp.line,
                            lp.col,
                            name
                        ),
                    );
                }
                None => {
                    self.audit_check(pos, 6, format!("precondition of `{}`: {}", name, show(&sc)), format!("prove `{}` before the call (an `if` guard or a narrower type) to remove this check", show(&sc)));
                    self.trap_unless(&v.op, 6);
                    self.stats.contracts_checked += 1;
                    self.apply_pos(&facts);
                }
            }
        }
        self.pop_scope();
        Ok(())
    }

    /// Постусловия на вызове: принимаются как факты о результате и сужают его диапазон.
    pub fn call_post(&mut self, def: &FnDef, args: &[Expr], cargs: &[V], ptys: &[Ty], rv: V, pos: Pos) -> R<V> {
        let (_, post, rn) = Self::contract_parts(def);
        if post.is_empty() || !matches!(rv.ty, Ty::Int(..) | Ty::Bool | Ty::F64) {
            return Ok(rv);
        }
        self.push_scope();
        let m = self.contract_map(def, args, cargs, ptys, pos)?;
        let rg = rv.ty.range();
        let tmp = self.add_var(&rn, Kind::Ssa(rv.clone()), rv.ty.clone(), false, rg);
        for c in &post {
            let sc = subst(c, &m);
            let (_, _, facts) = self.prove(&sc)?;
            self.apply_pos(&facts);
        }
        self.pop_scope();
        let mut out = rv;
        if let (Ty::Int(..), Some(r)) = (&out.ty, self.f.ranges[tmp]) {
            out.ty = Ty::Int(r.0, r.1);
        }
        self.f.last_post = Some(tmp);
        Ok(out)
    }

    /// На входе в функцию предусловия принимаются как факты.
    pub fn assume_pre(&mut self, def: &FnDef) -> R<()> {
        let (pre, post, rn) = Self::contract_parts(def);
        for p in def.params.iter().filter(|p| p.mutable) {
            for c in pre.iter().chain(post.iter()) {
                if mentions(c, &p.name) {
                    return err(leftmost(c), format!("a contract cannot mention the `mut` parameter `{}`\n= label: `{}` can change inside the function\n= help: copy it into a local variable instead", p.name, p.name));
                }
            }
        }
        for c in &pre {
            let (_v, f) = self.cond(c)?;
            self.apply_pos(&f);
        }
        self.f.posts = post;
        self.f.ret_name = rn;
        Ok(())
    }

    /// На `return` постусловия доказываются или проверяются во время выполнения.
    pub fn check_posts(&mut self, v: &V, pos: Pos) -> R<()> {
        if !matches!(v.ty, Ty::Int(..) | Ty::Bool | Ty::F64) {
            let c = self.f.posts[0].clone();
            return err(leftmost(&c), "postconditions are supported for scalar results only (integer, bool, f64)");
        }
        let posts = self.f.posts.clone();
        self.push_scope();
        let rg = v.ty.range();
        let rn = self.f.ret_name.clone();
        let rid = self.add_var(&rn, Kind::Ssa(v.clone()), v.ty.clone(), false, rg);
        if let Some((Some(src), off)) = self.f.tail_lin.take() {
            // результат = src + off
            self.f.ranges.add_diff(rid, src, off);
            self.f.ranges.add_diff(src, rid, -off);
        }
        for c in &posts {
            let (d, cv, _f) = self.prove(c)?;
            match d {
                Some(true) => self.stats.contracts_proven += 1,
                Some(false) => {
                    let lp = leftmost(c);
                    return err(
                        pos,
                        format!(
                            "postcondition of `{}` is violated: `{}`\n= label: the returned value can never satisfy it\n= at {}:{} postcondition declared here",
                            self.f.fn_name,
                            show(c),
                            lp.line,
                            lp.col
                        ),
                    );
                }
                None => {
                    let fname = self.f.fn_name.clone();
                    self.audit_check(leftmost(c), 7, format!("postcondition of `{}`: {}", fname, show(c)), "strengthen the result type, or `where` clauses of the parameters, so that the compiler can prove it".into());
                    self.trap_unless(&cv.op, 7);
                    self.stats.contracts_checked += 1;
                }
            }
        }
        self.pop_scope();
        Ok(())
    }
}
