//! Тайпчек: проверяет типы, диапазоны и контракты и строит типизированный IR (`tir::Module`).
//!
//! Подмодули:
//! - `base` — состояние компилятора (`ctx`), эмиссия, раскладка типов, области видимости;
//! - `items` — функции, контракты, `par for`;
//! - `flow` — блоки, `if`/циклы, `match`;
//! - `exprs` — выражения: арифметика, условия, места, литералы, вызовы, встроенные функции, `Vec`.
//!
//! Фаза не знает ничего про синтаксис LLVM: результат — `tir::Module`, который печатает `codegen`.
//! Анализ и построение TIR идут за один обход дерева (доказательство и эмиссия проверки/без неё
//! принимаются в одной точке), чистые части анализа вынесены в `sema`.

pub mod base;
pub mod exprs;
pub mod flow;
pub mod items;

pub use base::ctx;

use crate::prelude::*;

impl Compiler {
    /// Создаёт компилятор по программе: регистрирует функции, структуры, enum, константы, статические массивы и алиасы.
    pub fn new(p: Program, cpu: String) -> R<Compiler> {
        let mut c = Compiler {
            fns: HashMap::new(),
            structs: HashMap::new(),
            enums: HashMap::new(),
            consts: HashMap::new(),
            const_stack: vec![],
            statics: p.statics.clone(),
            audit: vec![],
            npar: 0,
            aliases: HashMap::new(),
            alias_pred: HashMap::new(),
            refined: HashMap::new(),
            adts: HashMap::new(),
            adt_progress: HashSet::new(),
            module: tir::Module { cpu, ..Default::default() },
            nstr: 0,
            nadt: 0,
            instances: HashMap::new(),
            queue: VecDeque::new(),
            ninst: 0,
            f: FnState::new(),
            stats: Stats::default(),
        };
        for f in p.fns {
            if c.fns.contains_key(&f.name) {
                return err(f.pos, format!("function `{}` defined twice", f.name));
            }
            c.fns.insert(f.name.clone(), Rc::new(f));
        }
        for s in p.structs {
            c.structs.insert(s.name.clone(), Rc::new(s));
        }
        for e in p.enums {
            c.enums.insert(e.name.clone(), Rc::new(e));
        }
        for k in p.consts {
            c.consts.insert(k.name.clone(), Rc::new(k));
        }
        for a in p.aliases {
            if a.pred.is_some() {
                c.alias_pred.insert(a.name.clone(), a.clone());
            }
            c.aliases.insert(a.name, a.ty);
        }
        Ok(c)
    }

    /// Компилирует всю программу: проверяет `const`, обходит очередь экземпляров функций, возвращает готовый `tir::Module`.
    pub fn compile_program(&mut self) -> R<tir::Module> {
        let main = match self.fns.get("main") {
            Some(m) => m.clone(),
            None => return Err("error: no `main` function".into()),
        };
        if !main.generics.is_empty() || !main.params.is_empty() {
            return err(main.pos, "`main` must have no parameters and no generics");
        }
        let (_, ret) = self.fn_sig(&main, &HashMap::new())?;
        self.check_consts()?;
        let ll = self.instantiate_fn(&main, HashMap::new(), vec![])?;
        // не-generic функции проверяются всегда, даже если не вызываются
        let mut names: Vec<String> = self.fns.keys().cloned().collect();
        names.sort();
        for n in names {
            let f = self.fns[&n].clone();
            if f.generics.is_empty() && n != "main" && !f.ext {
                self.instantiate_fn(&f, HashMap::new(), vec![])?;
            }
        }
        while let Some(inst) = self.queue.pop_front() {
            self.compile_fn(inst)?;
        }
        let entry_ret = match &ret {
            Ty::Int(l, h) => Some((fit(*l, *h), *l < 0)),
            Ty::Unit => None,
            _ => return err(main.pos, "`main` must return () or an integer"),
        };
        let mut m = std::mem::take(&mut self.module);
        m.entry = Some(tir::Entry { callee: ll, ret: entry_ret });
        Ok(m)
    }
}
