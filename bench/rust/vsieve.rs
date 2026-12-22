use std::hint::black_box;
use std::time::Instant;
fn sieve(s: &mut [bool]) -> u64 {
    for i in 0..s.len() { s[i] = true; }
    s[0] = false; s[1] = false;
    let n = s.len();
    let mut i = 2usize;
    while i * i < n {
        if s[i] {
            let mut j = i * i;
            while j < n { s[j] = false; j += i; }
        }
        i += 1;
    }
    let mut c = 0u64;
    for k in 0..s.len() { if s[k] { c = c.wrapping_add(1); } }
    c
}
fn main() {
    let n = black_box(20_000_001usize);
    let mut v = vec![false; n];
    let t0 = Instant::now();
    let mut total = 0u64;
    for _ in 0..5 { total = total.wrapping_add(sieve(black_box(&mut v))); }
    println!("primes*5 {total} ms {}", t0.elapsed().as_millis());
}
