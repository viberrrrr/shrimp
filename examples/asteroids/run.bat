@echo off
chcp 65001 >nul
rem Сборка и запуск Asteroids.
rem Нужен raylib для Windows (MSVC, динамическая версия): каталог с raylib.dll и raylibdll.lib.
rem   set RAYLIB=C:\path\to\raylib\lib
rem   examples\asteroids\run.bat
set ROOT=%~dp0..\..
if "%RAYLIB%"=="" set RAYLIB=%ROOT%\third_party\raylib\raylib-5.5_win64_msvc16\lib
if not exist "%RAYLIB%\raylib.dll" (
  echo Задайте RAYLIB — каталог, где лежат raylib.dll и raylibdll.lib
  exit /b 1
)
set OUT=%ROOT%\out
if not exist "%OUT%" mkdir "%OUT%"
"%ROOT%\shrimpc\target\release\shrimpc.exe" "%~dp0asteroids.shr" -o "%OUT%\asteroids.exe" -L "%RAYLIB%" -l raylibdll || exit /b 1
copy /y "%RAYLIB%\raylib.dll" "%OUT%\" >nul
"%OUT%\asteroids.exe"
