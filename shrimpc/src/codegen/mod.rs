//! Фаза кодогенерации: печатает TIR (`tir::Module`) в текст LLVM IR.
//!
//! Здесь нет ни типов Shrimp, ни диапазонов, ни доказательств: все решения приняты в `typeck`.
//! Фаза знает только синтаксис LLVM, ABI рантайма (`rt.rs`) и список нужных `declare`.

mod print;

pub use print::emit_module;
