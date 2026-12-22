use std::hint::black_box;
use std::time::Instant;
const N: usize = 256;
type M = [[f64; N]; N];

fn matmul(a: &M, b: &M, c: &mut M) {
    for i in 0..N {
        for k in 0..N {
            let aik = a[i][k];
            for j in 0..N { c[i][j] = c[i][j] + aik * b[k][j]; }
        }
    }
}

fn main() {
    let mut a: Box<M> = vec![[0.0; N]; N].into_boxed_slice().try_into().unwrap();
    let mut b: Box<M> = vec![[0.0; N]; N].into_boxed_slice().try_into().unwrap();
    let mut c: Box<M> = vec![[0.0; N]; N].into_boxed_slice().try_into().unwrap();
    for i in 0..N { for j in 0..N {
        a[i][j] = ((i + j) % 10) as f64 * 0.1;
        b[i][j] = ((i * j) % 10) as f64 * 0.1;
    } }
    let t0 = Instant::now();
    for _ in 0..40 { matmul(black_box(&a), black_box(&b), black_box(&mut c)); }
    println!("checksum {} ms {}", c[17][33] + c[200][100], t0.elapsed().as_millis());
}
