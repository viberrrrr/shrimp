# Примеры

Запуск одного: `shrimpc examples/refinement.shr --run` (из корня проекта). Запуск всех: `bash examples/run_all.sh` (или `examples\run_all.bat` в cmd/PowerShell) (флаг `--no-errors` пропускает примеры ошибок, аргумент-подстрока выбирает примеры по имени, например `bash examples/run_all.sh par`). Ожидаемый вывод лежит рядом в `.expected`.

| Файл | О чём |
|---|---|
| `hello.shr` | минимальная программа |
| `features.shr` | структуры, enum, generics, const-generics, `match` |
| `refinement.shr` | интервальные типы, `type ... where`, сужение по условиям |
| `vec_slices.shr` | `Vec<T>`, срезы, владение, устранение проверок границ |
| `contracts.shr` | `where` на функциях: пред- и постусловия (последняя строка завершается ловушкой, код 101) |
| `parallel.shr` | `par for`: параллельные циклы без гонок |
| `modules/main.shr` | `mod`, `pub`, `use`, `super`, glob, файловый модуль `geometry.shr` |

### Игра: `asteroids/`

Asteroids на raylib + libc через `extern fn`: [`asteroids/asteroids.shr`](asteroids/asteroids.shr), привязки в `raylib.shr` и `libc.shr`. Нужен raylib для Windows (динамическая версия: `raylib.dll` и `raylibdll.lib`), запуск: `set RAYLIB=<каталог с ними>` и `examples\asteroids\run.bat`. Управление: ← → поворот, ↑ тяга, пробел огонь, Enter новая игра.

## Примеры ошибок (`errors/`)

Каждая программа специально не компилируется. Рядом лежит `.out`: точный вывод компилятора без цвета (`NO_COLOR=1`).
Смотреть вживую: `shrimpc examples/errors/use_after_move.shr`.

| Файл | Ошибка |
|---|---|
| `refinement_violation` | значение нарушает предикат `type Port = u16 where self >= 1` |
| `type_mismatch` | константа не помещается в тип |
| `overflow_range` | аргумент вне диапазона параметра |
| `index_out_of_bounds` | индекс заведомо за границами массива |
| `use_after_move` | использование `Vec` после перемещения |
| `precondition` / `postcondition` | заведомо нарушенный контракт `where` |
| `aliasing` | `&mut` и вторая ссылка на одно значение в одном вызове |
| `immutable` | присваивание неизменяемой переменной |
| `non_exhaustive` | `match` не покрывает все варианты |
| `private_item` / `parent_scope` | приватный элемент модуля; имя корня без `use` |
| `par_write_outer` / `par_race_read` | потенциальная гонка данных в `par for` |

Тесты `tests/run_tests.sh` сверяют и `.expected`, и `.out`, так что примеры не устаревают.
