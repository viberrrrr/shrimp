@echo off
chcp 65001 >nul
rem Запускает все примеры: сначала рабочие программы, затем примеры ошибок.
rem Перед выводом каждого примера печатается его название, сам вывод выделен отступом и цветной полосой.
rem Использование: examples\run_all.bat [--no-errors] [подстрока-в-имени]
setlocal DisableDelayedExpansion
cd /d "%~dp0.."
set "S=shrimpc\target\release\shrimpc.exe"
if not exist out mkdir out
if not exist "%S%" (
  echo Компилятор не собран: cd shrimpc ^&^& cargo build --release
  exit /b 2
)

rem ESC-символ для цветов (Windows 10+ понимает ANSI)
for /f %%e in ('echo prompt $E^| cmd') do set "ESC=%%e"
set "B=%ESC%[1m" & set "G=%ESC%[32m" & set "R=%ESC%[31m" & set "C=%ESC%[36m" & set "D=%ESC%[2m" & set "Z=%ESC%[0m"

set "show_errors=1"
set "filter="
:args
if "%~1"=="" goto args_done
if /i "%~1"=="--no-errors" (set "show_errors=0") else (set "filter=%~1")
shift
goto args
:args_done

set /a ok=0, bad=0

for %%f in (examples\hello examples\features examples\refinement examples\vec_slices examples\contracts examples\parallel examples\modules\main examples\std_demo) do call :run_ok "%%f"
if "%show_errors%"=="1" for %%f in (examples\errors\*.shr) do call :run_err "%%f"

echo.
echo %B%%ok% примеров отработало как ожидалось%Z%
if %bad% gtr 0 echo %R%%bad% с неожиданным результатом%Z%
if %bad% gtr 0 exit /b 1
exit /b 0

rem ---------------------------------------------------------------- рабочая программа
:run_ok
set "f=%~1"
call :match "%f%" || exit /b 0
echo.
echo %C%━━ %B%%f:\=/%%Z%%C% %D%(программа)%Z%
"%S%" "%f%.shr" -o out\ex_run.exe > out\ex_log.txt 2>&1
if errorlevel 1 (
  call :bar "%R%" out\ex_log.txt
  set /a bad+=1
  exit /b 0
)
out\ex_run.exe > out\ex_log.txt 2>&1
set "code=%errorlevel%"
call :bar "%G%" out\ex_log.txt
rem код 101 — осознанная ловушка рантайма (пример контрактов), не сбой
if "%code%"=="0" (set /a ok+=1 & exit /b 0)
echo   %R%┗ код выхода %code%%Z%
if "%code%"=="101" (set /a ok+=1) else (set /a bad+=1)
exit /b 0

rem ---------------------------------------------------------------- пример ошибки
:run_err
set "f=%~1"
call :match "%f%" || exit /b 0
echo.
echo %C%━━ %B%%f:\=/%%Z%%C% %D%(ожидаемая ошибка компиляции)%Z%
set "FORCE_COLOR=1"
"%S%" "%f%" -o out\ex_run.exe > out\ex_log.txt 2>&1
if errorlevel 1 (
  call :bar "%R%" out\ex_log.txt
  set /a ok+=1
) else (
  echo скомпилировалось, а должно было упасть> out\ex_log.txt
  call :bar "%R%" out\ex_log.txt
  set /a bad+=1
)
set "FORCE_COLOR="
exit /b 0

rem ---------------------------------------------------------------- фильтр по имени (errorlevel 1, если не подходит)
:match
if "%filter%"=="" exit /b 0
setlocal EnableDelayedExpansion
set "x=%~1"
if not "!x:%filter%=!"=="!x!" (endlocal & exit /b 0)
endlocal & exit /b 1

rem ---------------------------------------------------------------- вывод файла с цветной полосой слева
:bar
set "col=%~1"
for /f "usebackq tokens=1* delims=:" %%a in (`findstr /n "^" "%~2"`) do (
  set "ln=%%b"
  setlocal EnableDelayedExpansion
  echo(  !col!┃%Z% !ln!
  endlocal
)
exit /b 0
