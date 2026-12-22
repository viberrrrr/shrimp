//! Разрешение типов: `TypeExpr` -> `Ty`, подстановка generic-параметров, вывод аргументов
//! по фактическим типам (`unify`) и подпись функции.

use crate::prelude::*;

impl Compiler {
    /// Раскрывает синтаксическое выражение типа в `Ty`: алиасы, generics, массивы, ссылки (только где разрешено), `int<lo, hi>`.
    pub fn resolve(&mut self, te: &TypeExpr, b: &Bind, allow_ref: bool) -> R<Ty> {
        match te {
            TypeExpr::Unit => Ok(Ty::Unit),
            TypeExpr::Ref(t, m, pos) => {
                if !allow_ref {
                    return err(*pos, "references are second-class in Shrimp: they may only appear as function parameter types");
                }
                let inner = if let TypeExpr::Slice(et, sp) = &**t {
                    let e = self.resolve(et, b, false)?;
                    if has_heap(&e) {
                        return err(*sp, "slice elements cannot be Vec or references");
                    }
                    Ty::Slice(Box::new(e))
                } else {
                    self.resolve(t, b, false)?
                };
                Ok(Ty::Ref(Box::new(inner), *m))
            }
            TypeExpr::Slice(_, pos) => err(*pos, "slices `[T]` must be behind a reference: use `&[T]` or `&mut [T]`"),
            TypeExpr::Array(t, n, pos) => {
                let e = self.resolve(t, b, false)?;
                if has_heap(&e) {
                    return err(*pos, "arrays cannot contain Vec (heap values live only in local variables)");
                }
                let len = self.ceval(n, b)?;
                if len < 0 || len > (1 << 40) {
                    return err(*pos, "invalid array length");
                }
                Ok(Ty::Array(Box::new(e), len as u64))
            }
            TypeExpr::Range(lo, hi, pos) => {
                let l = self.ceval(lo, b)?;
                let h = self.ceval(hi, b)?;
                if l > h {
                    return err(*pos, format!("empty integer range int<{}, {}>", l, h));
                }
                if fit(l, h) > 64 {
                    return err(*pos, "integer ranges must fit into 64 bits");
                }
                Ok(Ty::Int(l, h))
            }
            TypeExpr::Const(e) => Ok(Ty::Const(self.ceval(e, b)?)),
            TypeExpr::Name(n, args, pos) => {
                if args.is_empty() {
                    if let Some(t) = b.get(n) {
                        return Ok(t.clone());
                    }
                    if let Some(t) = prim_ty(n) {
                        return Ok(t);
                    }
                    if let Some(a) = self.aliases.get(n).cloned() {
                        let base = self.resolve(&a, &HashMap::new(), allow_ref)?;
                        if let Some(ad) = self.alias_pred.get(n).cloned() {
                            let (lo, hi) = match base.range() {
                                Some(r) if matches!(base, Ty::Int(..)) => r,
                                _ => return err(ad.pred_pos, format!("`where` on `{}`: only integer types can be refined", n)),
                            };
                            let rg = self.refine_interval(ad.pred.as_ref().unwrap(), (lo, hi), n)?;
                            self.refined.entry(rg).or_insert(ad);
                            return Ok(Ty::Int(rg.0, rg.1));
                        }
                        return Ok(base);
                    }
                }
                if n == "Vec" && args.len() == 1 {
                    let e = self.resolve(&args[0], b, false)?;
                    if has_heap(&e) {
                        return err(*pos, "Vec elements cannot be Vec, slices or references");
                    }
                    return Ok(Ty::Vec(Box::new(e)));
                }
                let ngen = if let Some(s) = self.structs.get(n) {
                    s.generics.len()
                } else if let Some(e) = self.enums.get(n) {
                    e.generics.len()
                } else {
                    return err(*pos, format!("unknown type `{}`\n= label: not a known type\n= help: built-in types are i8..i64, u8..u64, f64, bool, `int<lo, hi>`, arrays `[T; N]`, `Vec<T>`", n));
                };
                if ngen != args.len() {
                    return err(*pos, format!("type `{}` expects {} generic argument(s), got {}", n, ngen, args.len()));
                }
                let mut targs = vec![];
                for a in args {
                    let t = self.resolve(a, b, false)?;
                    targs.push(t);
                }
                let ty = Ty::Adt(n.clone(), targs);
                self.ensure_adt(&ty, *pos)?;
                Ok(ty)
            }
        }
    }

    /// Типы параметров и результата функции при заданных generic-привязках.
    pub fn fn_sig(&mut self, def: &FnDef, b: &Bind) -> R<(Vec<Ty>, Ty)> {
        let mut ps = vec![];
        for p in &def.params {
            ps.push(self.resolve(&p.ty, b, true)?);
        }
        let r = match &def.ret {
            Some(t) => self.resolve(t, b, false)?,
            None => Ty::Unit,
        };
        Ok((ps, r))
    }

    /// Заказывает экземпляр generic/обычной функции: выдаёт LLVM-имя и ставит в очередь на компиляцию.
    pub fn instantiate_fn(&mut self, def: &Rc<FnDef>, bind: Bind, targs: Vec<Ty>) -> R<String> {
        let key = (def.name.clone(), targs);
        if let Some(n) = self.instances.get(&key) {
            return Ok(n.clone());
        }
        self.ninst += 1;
        let ll = if def.name == "main" { "shrimp_main".to_string() } else { format!("f{}.{}", self.ninst, def.name) };
        self.instances.insert(key, ll.clone());
        self.queue.push_back(Inst { def: def.clone(), bind, ll: ll.clone() });
        Ok(ll)
    }

    /// Выводит generic-аргументы по типу фактического аргумента (заполняет `b`).
    pub fn unify(&mut self, te: &TypeExpr, actual: &Ty, gens: &[Generic], b: &mut Bind, top: bool) {
        match te {
            TypeExpr::Name(n, args, _) => {
                if args.is_empty() && gens.iter().any(|g| &g.name == n) {
                    if !b.contains_key(n) {
                        let t = match actual {
                            Ty::Int(l, h) if top => canon32(*l, *h).unwrap_or(actual.clone()),
                            Ty::Never | Ty::Ref(..) => return,
                            _ => actual.clone(),
                        };
                        b.insert(n.clone(), t);
                    }
                } else if n == "Vec" && args.len() == 1 {
                    if let Ty::Vec(e) = actual {
                        self.unify(&args[0], e, gens, b, false);
                    }
                } else if let Ty::Adt(an, aargs) = actual {
                    if an == n && aargs.len() == args.len() {
                        for (t, a) in args.iter().zip(aargs.iter()) {
                            self.unify(t, a, gens, b, false);
                        }
                    }
                }
            }
            TypeExpr::Array(t, len, _) => {
                if let Ty::Array(e, n) = actual {
                    self.unify(t, e, gens, b, false);
                    if let EK::Path(p) = &len.k {
                        if p.len() == 1 && gens.iter().any(|g| g.name == p[0]) && !b.contains_key(&p[0]) {
                            b.insert(p[0].clone(), Ty::Const(*n as i128));
                        }
                    }
                }
            }
            TypeExpr::Slice(t, _) => match actual {
                Ty::Slice(e) | Ty::Vec(e) | Ty::Array(e, _) => self.unify(t, e, gens, b, false),
                _ => {}
            },
            TypeExpr::Ref(t, _, _) => {
                if let Ty::Ref(a, _) = actual {
                    self.unify(t, a, gens, b, false);
                }
            }
            _ => {}
        }
    }
}
