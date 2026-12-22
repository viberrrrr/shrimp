//! Семантический анализ: типы, диапазоны, контракты, проверка гонок.
//!
//! Модуль не генерирует LLVM IR. Часть функций — методы `Compiler` (им нужны таблицы
//! структур, констант и переменных), но они только проверяют и вычисляют.

pub mod consteval;
pub mod contracts;
pub mod flow;
pub mod narrow;
pub mod parcheck;
pub mod range;
pub mod refine;
pub mod typeck;
pub mod types;
