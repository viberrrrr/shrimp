#!/bin/bash
# Прогоняет каждый бенчмарк 7 раз и печатает min/median (мс).
cd "$(dirname "$0")/.."
stat() { sort -n | awk '{a[NR]=$1} END{printf "min %5d  median %5d", a[1], a[int((NR+1)/2)]}'; }
for b in dot sieve matmul hash; do
  echo "=== $b"
  printf "  %-16s" "shrimp"
  for i in 1 2 3 4 5 6 7; do ./out/$b.exe | grep '^ms' | awk '{print $2}'; done | stat; echo
  for i in 1 2 3 4 5 6 7; do ./out/${b}_rs.exe; done > out/$b.rs.log
  if grep -q ':' out/$b.rs.log; then
    for tag in $(grep -o '^[a-z0-9-]*:' out/$b.rs.log | sort -u | tr -d ':'); do
      printf "  %-16s" "rust ($tag)"
      grep "^$tag:" out/$b.rs.log | sed 's/.* ms //' | stat; echo
    done
  else
    printf "  %-16s" "rust"
    sed 's/.* ms //' out/$b.rs.log | stat; echo
  fi
done
