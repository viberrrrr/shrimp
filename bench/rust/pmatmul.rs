// то же на Rust: однопоточная версия и ручные потоки через std::thread::scope
use std::hint::black_box;
use std::time::Instant;
const N: usize = 512;

fn serial(a: &[[f64; N]; N], b: &[[f64; N]; N], c: &mut [[f64; N]; N]) {
    for i in 0..N {
        for k in 0..N {
            let aik = a[i][k];
            for j in 0..N { c[i][j] += aik * b[k][j]; }
        }
    }
}

fn parallel(a: &[[f64; N]; N], b: &[[f64; N]; N], c: &mut [[f64; N]; N]) {
    let t = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1);
    let rows = (N + t - 1) / t;
    std::thread::scope(|s| {
        for (ci, chunk) in c.chunks_mut(rows).enumerate() {
            s.spawn(move || {
                for (r, row) in chunk.iter_mut().enumerate() {
                    let i = ci * rows + r;
                    for k in 0..N {
                        let aik = a[i][k];
                        for j in 0..N { row[j] += aik * b[k][j]; }
                    }
                }
            });
        }
    });
}

fn main() {
    let mut a = Box::new([[0f64; N]; N]);
    let mut b = Box::new([[0f64; N]; N]);
    let mut c = Box::new([[0f64; N]; N]);
    for i in 0..N { for j in 0..N {
        a[i][j] = ((i + j) % 10) as f64 * 0.1;
        b[i][j] = ((i * j) % 10) as f64 * 0.1;
    } }
    let t0 = Instant::now();
    for _ in 0..5 { serial(black_box(&a), black_box(&b), black_box(&mut c)); }
    println!("serial   checksum {} ms {}", c[17][33] + c[200][100], t0.elapsed().as_millis());
    for row in c.iter_mut() { for x in row.iter_mut() { *x = 0.0; } }
    let t1 = Instant::now();
    for _ in 0..5 { parallel(black_box(&a), black_box(&b), black_box(&mut c)); }
    println!("parallel checksum {} ms {}", c[17][33] + c[200][100], t1.elapsed().as_millis());
}
