//! Общий набор имён для модулей компилятора: `use crate::prelude::*;`.

pub(crate) use crate::tir;
pub use crate::tir::{Arg, ArgAttr, BinOp, Callee, CastOp, FBinOp, FPred, Flags, IPred, Intr, LTy, Opd, Rt, Term};
pub use crate::typeck::ctx::*;
pub use crate::sema::contracts::*;
pub use crate::sema::flow::*;
pub use crate::sema::narrow::*;
pub use crate::sema::parcheck::analyze;
pub use crate::sema::range::*;
pub use crate::sema::types::*;
pub use crate::syntax::ast::*;
pub use std::collections::{HashMap, HashSet, VecDeque};
pub use std::rc::Rc;
