#!/bin/bash
# Регрессионные тесты: ok/*.shr и examples/*.shr сравниваются с .expected; fail/*.shr должны не компилироваться с нужной ошибкой.
cd "$(dirname "$0")/.."
S=./shrimpc/target/release/shrimpc; pass=0; fail=0
for f in examples/hello examples/features examples/refinement examples/vec_slices examples/modules/main examples/contracts examples/parallel tests/ok/stress tests/ok/heap tests/ok/slice_eq tests/ok/mods/main tests/ok/contracts tests/ok/par tests/ok/ffi tests/ok/std_math tests/ok/std_bytes tests/ok/std_sort tests/ok/std_rand_hash tests/ok/std_io; do
  rm -f out/std_io_test.txt
  $S $f.shr -o out/t.exe >/dev/null 2>&1; ./out/t.exe > out/t.out 2>/dev/null
  if diff -q out/t.out $f.expected >/dev/null; then pass=$((pass+1)); else fail=$((fail+1)); echo "FAIL $f"; fi
done
for f in examples/errors/*.shr; do
  NO_COLOR=1 $S $f -o out/t.exe > out/t.err 2>&1
  if diff -q out/t.err ${f%.shr}.out >/dev/null; then pass=$((pass+1)); else fail=$((fail+1)); echo "FAIL $f (output changed)"; fi
done
for f in tests/fail/*.shr; do
  want=$(cat ${f%.shr}.err); got=$($S $f -o out/t.exe 2>&1)
  if echo "$got" | grep -qF -- "$want"; then pass=$((pass+1)); else fail=$((fail+1)); echo "FAIL $f (wanted: $want) got: $got"; fi
done
echo "passed $pass, failed $fail"; [ $fail -eq 0 ]
