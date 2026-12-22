use std::hint::black_box;
use std::time::Instant;

fn run(n: u64, t: &[u32; 1024]) -> u64 {
    let mut x: u64 = 88172645463325252;
    let mut acc: u64 = 0;
    for _ in 0..n {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        acc = acc.wrapping_add(t[(x & 1023) as usize] as u64);
    }
    acc
}

fn main() {
    let mut t = Box::new([0u32; 1024]);
    for i in 0..1024 { t[i] = (i as u32).wrapping_mul(2654435761); }
    let t0 = Instant::now();
    let r = run(black_box(400_000_000), black_box(&t));
    println!("acc {r} ms {}", t0.elapsed().as_millis());
}
