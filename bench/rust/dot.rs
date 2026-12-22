use std::hint::black_box;
use std::time::Instant;
const N: usize = 16384;

fn dot(a: &[f64; N], b: &[f64; N]) -> f64 {
    let mut s = 0.0;
    for i in 0..N { s += a[i] * b[i]; }
    s
}
// "лучший ручной Rust": 8 независимых аккумуляторов
fn dot8(a: &[f64; N], b: &[f64; N]) -> f64 {
    let mut s = [0.0f64; 8];
    for i in 0..N / 8 {
        for l in 0..8 { s[l] += a[i * 8 + l] * b[i * 8 + l]; }
    }
    s.iter().sum()
}

fn main() {
    let mut a = Box::new([0.0f64; N]);
    let mut b = Box::new([0.0f64; N]);
    for i in 0..N { a[i] = (i % 100) as f64 * 0.01; b[i] = (i % 7) as f64 * 0.5; }
    for (name, f) in [("plain", dot as fn(&[f64; N], &[f64; N]) -> f64), ("8-acc", dot8)] {
        let mut a2 = a.clone();
        let t0 = Instant::now();
        let mut total = 0.0;
        for _ in 0..200000 {
            a2[0] += 1.0;
            total += f(black_box(&a2), black_box(&b));
        }
        println!("{name}: checksum {total} ms {}", t0.elapsed().as_millis());
    }
}
