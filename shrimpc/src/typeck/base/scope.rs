//! Области видимости и переменные функции; освобождение `Vec` на выходе из областей
//! (drop-флаги для условно перемещённых значений).

use crate::prelude::*;

impl Compiler {
    /// Индекс переменной по имени (с учётом вложенных областей).
    pub fn lookup(&self, name: &str) -> Option<usize> {
        for s in self.f.scopes.iter().rev() {
            if let Some(&i) = s.get(name) {
                return Some(i);
            }
        }
        None
    }

    /// Объявляет переменную в текущей области.
    pub fn add_var(&mut self, name: &str, kind: Kind, ty: Ty, mutable: bool, range: Option<Rg>) -> usize {
        let id = self.f.vars.len();
        let depth = self.f.scopes.len() - 1;
        self.f.vars.push(Var { name: name.to_string(), kind, ty, mutable, depth });
        self.f.ranges.resize(id);
        self.f.ranges.push(range);
        self.f.scopes.last_mut().unwrap().insert(name.to_string(), id);
        id
    }

    /// Открывает область видимости.
    pub fn push_scope(&mut self) {
        self.f.scopes.push(HashMap::new());
        self.f.vec_scopes.push(vec![]);
    }

    /// Закрывает область: освобождает объявленные в ней `Vec`.
    pub fn pop_scope(&mut self) {
        self.f.scopes.pop();
        self.f.vec_scopes.pop();
    }

    /// Vec-переменная получает drop-флаг и освобождается при выходе из области видимости.
    pub fn register_vec(&mut self, id: usize) {
        let fl = self.alloca(&Ty::Bool);
        self.store(LTy::I(1), Opd::Bool(true), &fl);
        self.f.vec_flags.insert(id, fl);
        self.f.vec_scopes.last_mut().unwrap().push(id);
    }

    /// Загружает поле `Vec` (0 — указатель, 1 — длина, 2 — ёмкость).
    pub fn vec_field(&mut self, vp: &Opd, k: u32) -> Opd {
        let p = self.field_ptr(LTy::VecHdr, vp, k);
        self.load(if k == 0 { LTy::Ptr } else { LTy::I(64) }, &p)
    }

    /// Освобождает `Vec`, если drop-флаг ещё взведён.
    pub fn drop_vec(&mut self, id: usize) {
        let flag = match self.f.vec_flags.get(&id) {
            Some(f) => f.clone(),
            None => return,
        };
        let vp = match &self.f.vars[id].kind {
            Kind::Mem(p) => p.clone(),
            _ => return,
        };
        let et = match &self.f.vars[id].ty {
            Ty::Vec(e) => (**e).clone(),
            _ => return,
        };
        let (sz, al) = self.size_align(&et);
        let f = self.load(LTy::I(1), &flag);
        let db = self.new_block("drop");
        let cb = self.new_block("dropend");
        self.cbr(&f, db, cb);
        self.set_cur(db);
        let p = self.vec_field(&vp, 0);
        let cap = self.vec_field(&vp, 2);
        let bytes = self.bin(BinOp::Mul, Flags::NONE, 64, cap, Opd::Int(sz as i128));
        self.call_rt(Rt::Free, vec![Arg::new(LTy::Ptr, p), Arg::new(LTy::I(64), bytes), Arg::new(LTy::I(64), Opd::Int(al as i128))]);
        self.store(LTy::I(1), Opd::Bool(false), &flag);
        self.br(cb);
        self.set_cur(cb);
    }

    /// Освободить Vec'и во всех областях видимости начиная с индекса `from` (для return/break/continue).
    pub fn drop_scopes(&mut self, from: usize) {
        let n = self.f.vec_scopes.len();
        for idx in (from..n).rev() {
            let ids = self.f.vec_scopes[idx].clone();
            for id in ids.iter().rev() {
                self.drop_vec(*id);
            }
        }
    }

    /// Служебная строка «moved here» для сообщений об использовании после перемещения.
    pub fn moved_note(&self, id: usize) -> String {
        match self.f.moved_at.get(&id) {
            Some(p) => format!("\n= at {}:{} value moved here", p.line, p.col),
            None => String::new(),
        }
    }
}
