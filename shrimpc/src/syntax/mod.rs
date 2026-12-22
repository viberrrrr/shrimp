//! Фронтенд: текст программы -> дерево.
//!
//! `lexer` разбивает на токены, `parser` строит `ast`, `modules` раскрывает дерево модулей
//! (`mod`, `use`, `pub`) в плоскую программу с mangled-именами `a.b.f`.

pub mod ast;
pub mod dump;
pub mod lexer;
pub mod modules;
pub mod parser;
