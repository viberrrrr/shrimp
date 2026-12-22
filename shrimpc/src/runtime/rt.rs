// Рантайм Shrimp: буферизованный вывод и trap'ы. Компонуется с объектным файлом программы.
#![no_main]
#![allow(non_snake_case)]
use std::cell::RefCell;
use std::io::Write;

thread_local! {
    static OUT: RefCell<Vec<u8>> = RefCell::new(Vec::with_capacity(1 << 16));
}

fn put(b: &[u8]) {
    OUT.with(|o| {
        let mut o = o.borrow_mut();
        o.extend_from_slice(b);
        if o.len() >= (1 << 16) {
            let so = std::io::stdout();
            let mut l = so.lock();
            let _ = l.write_all(&o);
            o.clear();
        }
    });
}

#[no_mangle]
pub extern "C" fn __shrimp_flush() {
    OUT.with(|o| {
        let mut o = o.borrow_mut();
        let so = std::io::stdout();
        let mut l = so.lock();
        let _ = l.write_all(&o);
        let _ = l.flush();
        o.clear();
    });
}
#[no_mangle]
pub extern "C" fn __shrimp_print_i64(x: i64) {
    put(x.to_string().as_bytes());
}
#[no_mangle]
pub extern "C" fn __shrimp_print_u64(x: u64) {
    put(x.to_string().as_bytes());
}
#[no_mangle]
pub extern "C" fn __shrimp_print_f64(x: f64) {
    put(format!("{}", x).as_bytes());
}
#[no_mangle]
pub extern "C" fn __shrimp_print_bool(x: i32) {
    put(if x != 0 { b"true" } else { b"false" });
}
#[no_mangle]
pub extern "C" fn __shrimp_print_str(p: *const u8, n: i64) {
    let s = unsafe { std::slice::from_raw_parts(p, n as usize) };
    put(s);
}
#[no_mangle]
pub extern "C" fn __shrimp_print_nl() {
    put(b"\n");
}
#[no_mangle]
pub extern "C" fn __shrimp_trap(code: i32) -> ! {
    // несколько потоков `par for` могут упасть одновременно: сообщает и завершает процесс только первый
    use std::sync::atomic::{AtomicBool, Ordering};
    static TRAPPED: AtomicBool = AtomicBool::new(false);
    if TRAPPED.swap(true, Ordering::SeqCst) {
        loop {
            std::thread::park();
        }
    }
    __shrimp_flush();
    let msg = match code {
        1 => "integer value out of the range required by its type (overflow or refinement violation)",
        2 => "array index out of bounds",
        3 => "division by zero",
        4 => "assertion failed",
        6 => "precondition (`where` clause) violated by the caller",
        7 => "postcondition (`where` clause) violated by the function",
        _ => "panic",
    };
    eprintln!("shrimp runtime error: {}", msg);
    std::process::exit(101);
}

#[no_mangle]
pub extern "C" fn __shrimp_clock_ns() -> u64 {
    use std::sync::OnceLock;
    static START: OnceLock<std::time::Instant> = OnceLock::new();
    let s = START.get_or_init(std::time::Instant::now);
    s.elapsed().as_nanos() as u64
}

use std::alloc::{alloc, dealloc, realloc, Layout};

#[no_mangle]
pub extern "C" fn __shrimp_alloc(size: u64, align: u64) -> *mut u8 {
    if size == 0 {
        return align as *mut u8;
    }
    let l = Layout::from_size_align(size as usize, align as usize).unwrap();
    let p = unsafe { alloc(l) };
    if p.is_null() {
        eprintln!("shrimp runtime error: out of memory");
        std::process::exit(101);
    }
    p
}

#[no_mangle]
pub extern "C" fn __shrimp_free(p: *mut u8, size: u64, align: u64) {
    if size == 0 {
        return;
    }
    unsafe { dealloc(p, Layout::from_size_align_unchecked(size as usize, align as usize)) }
}

// v = { ptr, len, cap }: увеличить ёмкость вдвое (минимум 4)
#[no_mangle]
pub extern "C" fn __shrimp_vec_grow(v: *mut [u64; 3], elem: u64, align: u64) {
    unsafe {
        let [ptr, _len, cap] = *v;
        let new_cap = if cap == 0 { 4 } else { cap * 2 };
        let np = if cap == 0 || elem == 0 {
            __shrimp_alloc(new_cap * elem, align)
        } else {
            let old = Layout::from_size_align_unchecked((cap * elem) as usize, align as usize);
            let p = realloc(ptr as *mut u8, old, (new_cap * elem) as usize);
            if p.is_null() {
                eprintln!("shrimp runtime error: out of memory");
                std::process::exit(101);
            }
            p
        };
        (*v)[0] = np as u64;
        (*v)[2] = new_cap;
    }
}

fn nthreads() -> usize {
    use std::sync::OnceLock;
    static N: OnceLock<usize> = OnceLock::new();
    *N.get_or_init(|| {
        if let Some(n) = std::env::var("SHRIMP_THREADS").ok().and_then(|s| s.parse::<usize>().ok()) {
            return n.max(1);
        }
        std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1)
    })
}

/// `par for`: диапазон [lo, hi) делится на куски, потоки берут их по очереди (динамическая балансировка).
#[no_mangle]
pub extern "C" fn __shrimp_par_for(f: extern "C" fn(*mut u8, i64, i64), env: *mut u8, lo: i64, hi: i64) {
    use std::sync::atomic::{AtomicI64, Ordering};
    if hi <= lo {
        return;
    }
    let n = (hi - lo) as u64;
    let threads = nthreads().min(n as usize);
    if threads <= 1 {
        f(env, lo, hi);
        return;
    }
    __shrimp_flush(); // вывод до цикла не должен перемешаться с выводом из потоков
    let chunk = ((n / (threads as u64 * 8)).max(1)) as i64;
    let next = AtomicI64::new(lo);
    let envp = env as usize;
    let work = || {
        loop {
            let s = next.fetch_add(chunk, Ordering::Relaxed);
            if s >= hi {
                break;
            }
            f(envp as *mut u8, s, (s + chunk).min(hi));
        }
        __shrimp_flush();
    };
    std::thread::scope(|sc| {
        for _ in 1..threads {
            sc.spawn(&work);
        }
        work();
    });
}
