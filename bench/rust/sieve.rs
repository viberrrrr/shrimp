use std::hint::black_box;
use std::time::Instant;
const N: usize = 20_000_000;

fn sieve_vec(s: &mut Vec<bool>) -> u64 {
    for i in 0..=N { s[i] = true; }
    s[0] = false; s[1] = false;
    let mut i = 2usize;
    while i * i <= N {
        if s[i] {
            let mut j = i * i;
            while j <= N { s[j] = false; j += i; }
        }
        i += 1;
    }
    let mut c = 0u64;
    for k in 0..=N { if s[k] { c = c.wrapping_add(1); } }
    c
}
fn sieve_arr(s: &mut [bool; N + 1]) -> u64 {
    for i in 0..=N { s[i] = true; }
    s[0] = false; s[1] = false;
    let mut i = 2usize;
    while i * i <= N {
        if s[i] {
            let mut j = i * i;
            while j <= N { s[j] = false; j += i; }
        }
        i += 1;
    }
    let mut c = 0u64;
    for k in 0..=N { if s[k] { c = c.wrapping_add(1); } }
    c
}

fn main() {
    let mut v = vec![false; N + 1];
    let t0 = Instant::now();
    let mut total = 0u64;
    for _ in 0..5 { total = total.wrapping_add(sieve_vec(black_box(&mut v))); }
    println!("vec:   primes*5 {total} ms {}", t0.elapsed().as_millis());
    let mut a: Box<[bool; N + 1]> = vec![false; N + 1].into_boxed_slice().try_into().unwrap();
    let t0 = Instant::now();
    let mut total = 0u64;
    for _ in 0..5 { total = total.wrapping_add(sieve_arr(black_box(&mut a))); }
    println!("array: primes*5 {total} ms {}", t0.elapsed().as_millis());
}
