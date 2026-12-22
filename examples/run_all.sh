#!/bin/bash
# Запускает все примеры: сначала рабочие программы, затем примеры ошибок.
# Перед выводом каждого примера печатается его название, сам вывод выделен отступом и цветной полосой.
# Использование: bash examples/run_all.sh [--no-errors] [подстрока-в-имени]
cd "$(dirname "$0")/.."
S=./shrimpc/target/release/shrimpc
mkdir -p out

if [ -t 1 ] || [ -n "$FORCE_COLOR" ]; then
  B=$'\e[1m'; G=$'\e[32m'; R=$'\e[31m'; C=$'\e[36m'; D=$'\e[2m'; Z=$'\e[0m'
else
  B=; G=; R=; C=; D=; Z=
fi

show_errors=1; filter=
for a in "$@"; do
  case "$a" in --no-errors) show_errors=0 ;; *) filter="$a" ;; esac
done

# печатает stdin с полосой слева
bar() { local c=$1; while IFS= read -r l || [ -n "$l" ]; do printf '  %s┃%s %s\n' "$c" "$Z" "$l"; done; }

header() { printf '\n%s━━ %s%s%s %s(%s)%s\n' "$C" "$B" "$1" "$Z$C" "$D" "$2" "$Z"; }

ok=0; bad=0

run_ok() {                       # $1 = путь без .shr
  local f=$1
  [[ -n "$filter" && "$f" != *"$filter"* ]] && return
  header "$f" "программа"
  if ! out=$($S "$f.shr" -o out/ex_run.exe 2>&1); then
    echo "$out" | bar "$R"; bad=$((bad+1)); return
  fi
  ./out/ex_run.exe 2>&1 | bar "$G"
  code=${PIPESTATUS[0]}
  if [ "$code" = 0 ]; then ok=$((ok+1)); else
    printf '  %s┗ код выхода %s%s\n' "$R" "$code" "$Z"
    # код 101 — осознанная ловушка рантайма (пример контрактов), не сбой
    [ "$code" = 101 ] && ok=$((ok+1)) || bad=$((bad+1))
  fi
}

run_err() {                      # $1 = путь .shr, пример должен не компилироваться
  local f=$1
  [[ -n "$filter" && "$f" != *"$filter"* ]] && return
  header "$f" "ожидаемая ошибка компиляции"
  out=$(FORCE_COLOR=${FORCE_COLOR:-} $S "$f" -o out/ex_run.exe 2>&1)
  if [ $? -eq 0 ]; then
    echo "скомпилировалось, а должно было упасть" | bar "$R"; bad=$((bad+1))
  else
    echo "$out" | bar "$R"; ok=$((ok+1))
  fi
}

for f in examples/hello examples/features examples/refinement examples/vec_slices \
         examples/contracts examples/parallel examples/modules/main examples/std_demo; do
  run_ok "$f"
done
if [ $show_errors = 1 ]; then
  for f in examples/errors/*.shr; do run_err "$f"; done
fi

printf '\n%s%s примеров отработало как ожидалось%s' "$B" "$ok" "$Z"
[ $bad -gt 0 ] && printf ', %s%s с неожиданным результатом%s' "$R" "$bad" "$Z"
printf '\n'
[ $bad -eq 0 ]
