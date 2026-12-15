#!/usr/bin/env bash
# Исполнять после сборки рабочей модели.
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Audit.BookIntakeExample
open Obligations.Audit.BookFill.Intake Obligations.Audit.BookFill.Intake.Examples
open Obligations.Audit.BookSanctionTests
open Obligations.Audit.BookFill.Versions.Tests (inspectPair)

def matchesCash (cash day : Nat) :=
  match processing (sample pending none none cash day) with
  | none => day < 7 || cash >= 2000
  | some v => 7 <= day && cash < 2000 &&
    v.before == 1500 && v.after == 1500 &&
    v.pool.originalCreditor == 1000 && v.pool.surety == 1000 &&
    v.split.toCreditor == min cash 1000 && v.split.toSurety == cash - 1000 &&
    v.split.surplus == 0 && v.amount == min 500 (1000 - cash)

def cashErrors :=
  [6,7,8,9].bind fun day => ((List.range 2101).filter (fun n => !(matchesCash n day))).map (fun n => (n,day))

def mismatch (fixed : Bool) (n : Nat) (a b : Int) :=
  verdict fixed n a b != (inspectPair fixed n a b).map Sum.inr

def discrepancies (fixed : Bool) (n : Nat) :=
  (List.range 31).bind fun a => (List.range 31).filter fun b => mismatch fixed n (Int.ofNat a) (Int.ofNat b)

def inspectGroup (fixed : Bool) (group : Nat) : IO Nat := do
  let mut bad := 0
  for n in List.range 28 do
    if n % 14 == group then
      bad := bad + (discrepancies fixed (n+12)).length
  return bad

run_cmd do
  for _ in List.range 64 do
    unless matchesCash 300 8 do throwError "Повторный расчёт изменил результат"
  let errors := cashErrors
  Lean.logInfo m!"Распределение выручки и проверка права. Проверено 8404, расхождений {errors.length}"
  unless errors.isEmpty do
    throwError "Неверные суммы или даты {errors.take 8}"
  for fixed in [false,true] do
    let jobs ← (List.range 14).mapM fun g =>
      IO.asTask (inspectGroup fixed g) (prio := .dedicated)
    let mut bad := 0
    for job in jobs do
      match job.get with
      | .ok n => bad := bad + n
      | .error e => throwError "Ошибка расчёта {e}"
    Lean.logInfo m!"Сборка из документов. Закрепление {fixed}. Проверено 26908, расхождений {bad}"
    unless bad == 0 do throwError "Неверная диагностика исходных дел"
LEAN
