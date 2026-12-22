//! Построитель TIR: базовые блоки, инструкции, временные значения, `alloca`, `memcpy`,
//! преобразования целых и ловушки (`trap_unless`) для проверок времени выполнения.
//!
//! Все функции здесь строят структуры `tir::Inst` / `tir::Term`; текст LLVM появляется только
//! в фазе `codegen`.

use crate::prelude::*;

impl Compiler {
    /// Создаёт новый базовый блок с меткой по подсказке и возвращает его номер.
    pub fn new_block(&mut self, hint: &str) -> usize {
        self.f.lblc += 1;
        let label = format!("{}.{}", hint, self.f.lblc);
        self.f.blocks.push(tir::Block { label, ins: vec![], term: None });
        self.f.blocks.len() - 1
    }

    /// Если текущий блок уже завершён, открывает «мёртвый» блок: код после `return`/`break` всё равно должен куда-то писаться.
    pub(crate) fn ensure_open(&mut self) {
        if self.f.blocks[self.f.cur].term.is_some() {
            let n = self.new_block("dead");
            self.f.cur = n;
        }
    }

    /// Добавляет инструкцию в текущий блок.
    pub fn push(&mut self, i: tir::Inst) {
        self.ensure_open();
        let c = self.f.cur;
        self.f.blocks[c].ins.push(i);
    }

    /// Добавляет инструкцию в указанный блок (или в текущий, если блок не задан).
    pub fn push_at(&mut self, blk: Option<usize>, i: tir::Inst) {
        match blk {
            Some(b) => self.f.blocks[b].ins.push(i),
            None => self.push(i),
        }
    }

    /// Завершает текущий блок терминатором.
    pub fn term(&mut self, t: Term) {
        self.ensure_open();
        let c = self.f.cur;
        self.f.blocks[c].term = Some(t);
    }

    /// Безусловный переход.
    pub fn br(&mut self, b: usize) {
        self.term(Term::Br(b));
    }

    /// Условный переход.
    pub fn cbr(&mut self, c: &Opd, t: usize, e: usize) {
        self.term(Term::CondBr(c.clone(), t, e));
    }

    /// Переключает текущий блок.
    pub fn set_cur(&mut self, b: usize) {
        self.f.cur = b;
    }

    /// Новое временное значение SSA.
    pub fn tmp(&mut self) -> Opd {
        self.f.reg += 1;
        Opd::Tmp(self.f.reg)
    }

    /// Выделяет слот в стековом кадре (инструкция уходит в блок `entry`) и возвращает указатель.
    pub fn alloca(&mut self, t: &Ty) -> Opd {
        self.f.reg += 1;
        let dst = Opd::Slot(self.f.reg);
        let (_, a) = self.size_align(t);
        let ty = self.lty(t);
        self.f.allocas.push(tir::Alloca { dst: dst.clone(), ty, align: a.max(1) });
        dst
    }

    // ---- конструкторы инструкций: возвращают результат в новом временном значении ----

    /// Целочисленная операция ширины `w`.
    pub fn bin(&mut self, op: BinOp, fl: Flags, w: u32, a: Opd, b: Opd) -> Opd {
        let dst = self.tmp();
        self.push(tir::Inst::Bin { dst: dst.clone(), op, fl, w, a, b });
        dst
    }

    /// Операция над `f64`; `fast` берётся из режима `@fast` текущей функции.
    pub fn fbin(&mut self, op: FBinOp, a: Opd, b: Opd) -> Opd {
        let dst = self.tmp();
        let fast = self.f.fast;
        self.push(tir::Inst::FBin { dst: dst.clone(), op, fast, a, b });
        dst
    }

    /// Сравнение целых ширины `w`.
    pub fn icmp(&mut self, pred: IPred, w: u32, a: Opd, b: Opd) -> Opd {
        let dst = self.tmp();
        self.push(tir::Inst::ICmp { dst: dst.clone(), pred, w, a, b });
        dst
    }

    /// Преобразование значения.
    pub fn icast(&mut self, op: CastOp, from: LTy, v: Opd, to: LTy) -> Opd {
        let dst = self.tmp();
        self.push(tir::Inst::Cast { dst: dst.clone(), op, from, v, to });
        dst
    }

    /// Загрузка из памяти.
    pub fn load(&mut self, ty: LTy, ptr: &Opd) -> Opd {
        let dst = self.tmp();
        self.push(tir::Inst::Load { dst: dst.clone(), ty, ptr: ptr.clone() });
        dst
    }

    /// Запись в память.
    pub fn store(&mut self, ty: LTy, val: Opd, ptr: &Opd) {
        self.push(tir::Inst::Store { ty, val, ptr: ptr.clone() });
    }

    /// Адрес элемента (`getelementptr inbounds`); индексы — пары «ширина, значение».
    pub fn gep(&mut self, ty: LTy, ptr: &Opd, idx: Vec<(u32, Opd)>) -> Opd {
        let dst = self.tmp();
        self.push(tir::Inst::Gep { dst: dst.clone(), ty, ptr: ptr.clone(), idx });
        dst
    }

    /// Адрес поля структуры по номеру: `gep T, ptr, i32 0, i32 k`.
    pub fn field_ptr(&mut self, ty: LTy, ptr: &Opd, k: u32) -> Opd {
        self.gep(ty, ptr, vec![(32, Opd::Int(0)), (32, Opd::Int(k as i128))])
    }

    /// Вызов; для не-`void` функции возвращает временное значение с результатом.
    pub fn icall(&mut self, ret: LTy, callee: Callee, args: Vec<Arg>) -> Opd {
        self.call_f(ret, callee, args, false)
    }

    /// Вызов с флагом fast-math (для встроенных функций над `f64`).
    pub fn call_f(&mut self, ret: LTy, callee: Callee, args: Vec<Arg>, fast: bool) -> Opd {
        let dst = if ret == LTy::Void { None } else { Some(self.tmp()) };
        self.push(tir::Inst::Call { dst: dst.clone(), ret, callee, args, fast });
        dst.unwrap_or(Opd::Undef)
    }

    /// Вызов функции рантайма без результата.
    pub fn call_rt(&mut self, rt: Rt, args: Vec<Arg>) {
        self.icall(LTy::Void, Callee::Rt(rt), args);
    }

    /// Копирует значение типа `t`; `mv = true` — `memmove` (области могут пересекаться).
    pub fn memcpy(&mut self, dst: &Opd, src: &Opd, t: &Ty, mv: bool) {
        self.memcpy_at(None, dst, src, t, mv);
    }

    /// То же в указанном блоке.
    pub fn memcpy_at(&mut self, blk: Option<usize>, dst: &Opd, src: &Opd, t: &Ty, mv: bool) {
        let (s, _) = self.size_align(t);
        if s == 0 {
            return;
        }
        let intr = if mv { Intr::Memmove } else { Intr::Memcpy };
        let args = vec![
            Arg::new(LTy::Ptr, dst.clone()),
            Arg::new(LTy::Ptr, src.clone()),
            Arg::new(LTy::I(64), Opd::Int(s as i128)),
            Arg::new(LTy::I(1), Opd::Bool(false)),
        ];
        self.push_at(blk, tir::Inst::Call { dst: None, ret: LTy::Void, callee: Callee::Intr(intr), args, fast: false });
    }

    /// Обнуляет `bytes` байт по указателю.
    pub fn memset0(&mut self, ptr: &Opd, bytes: u64) {
        let args = vec![
            Arg::new(LTy::Ptr, ptr.clone()),
            Arg::new(LTy::I(8), Opd::Int(0)),
            Arg::new(LTy::I(64), Opd::Int(bytes as i128)),
            Arg::new(LTy::I(1), Opd::Bool(false)),
        ];
        self.icall(LTy::Void, Callee::Intr(Intr::Memset), args);
    }

    /// Операнд значения (константы остаются `Opd::Int`: ширину при печати задаёт инструкция).
    pub fn opnd(&self, v: &V) -> Opd {
        v.op.clone()
    }

    /// Приводит целое к ширине `bits` (расширение с учётом знака / усечение) в указанном блоке.
    pub fn int_conv_at(&mut self, blk: Option<usize>, v: &V, bits: u32) -> Opd {
        if let Some(c) = v.is_const() {
            return Opd::Int(c);
        }
        if v.bits == bits {
            return v.op.clone();
        }
        let t = self.tmp();
        let op = if v.bits < bits {
            if v.sg {
                CastOp::SExt
            } else {
                CastOp::ZExt
            }
        } else {
            CastOp::Trunc
        };
        self.push_at(blk, tir::Inst::Cast { dst: t.clone(), op, from: LTy::I(v.bits), v: v.op.clone(), to: LTy::I(bits) });
        t
    }

    /// То же в текущем блоке.
    pub fn int_conv(&mut self, v: &V, bits: u32) -> Opd {
        self.int_conv_at(None, v, bits)
    }

    /// Запись для `--audit`: проверка, которую компилятор не смог доказать.
    pub fn audit_check(&mut self, pos: Pos, code: u32, what: String, fix: String) {
        let f = self.f.fn_name.clone();
        if !self.audit.iter().any(|a| a.pos.line == pos.line && a.pos.col == pos.col && a.code == code && a.what == what) {
            self.audit.push(AuditItem { pos, code, what, fix, func: f });
        }
    }

    /// Если `ok` ложно, завершает программу с кодом ловушки (1 диапазон, 2 границы, 3 деление, 4 assert, 5 panic, 6 предусловие, 7 постусловие).
    pub fn trap_unless(&mut self, ok: &Opd, code: u32) {
        let cont = self.new_block("ok");
        let fail = self.new_block("trap");
        self.cbr(ok, cont, fail);
        self.set_cur(fail);
        self.trap(code);
        self.set_cur(cont);
    }

    /// Вызов ловушки рантайма и завершение блока.
    pub fn trap(&mut self, code: u32) {
        self.call_rt(Rt::Trap, vec![Arg::new(LTy::I(32), Opd::Int(code as i128))]);
        self.term(Term::Unreachable);
    }
}
