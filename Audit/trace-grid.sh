#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Audit.BookTraceConflict
open Obligations.Audit.BookFill.Intake Obligations.Audit.BookFill.Intake.OriginTrace
open Obligations.Audit.BookReadings

def checkInput (n k : Nat) (i : Bool) :=
  match Desk.readForm (forms ((n,i),k)) with
  | none => false
  | some d =>
    match decode d with
    | none => false
    | some p => p.other == k && passes p

run_cmd do
  for i in [false,true] do
    unless Desk.compact bankExample (fun _ => false) sarbash [i] do
      throwError "Не удалось собрать отдельное дело {i}"
  if Desk.compact bankExample (fun _ => false) sarbash [false,true] then
    throwError "Утрачен конфликт банковских наблюдений"
  let mut count := 0
  for n in [0,15,16,17,1000000] do
    for k in [0,1,99,100,101,1000000,18446744073709551616] do
      for i in [false,true] do
        unless checkInput n k i do throwError "Изменение данных {n}, {k}, {i}"
        count := count + 1
      unless Desk.compact (fun i => forms ((n,i),k)) (fun _ => false) sarbash [false,true] do
        throwError "Неожиданный конфликт {n}, {k}"
  Lean.logInfo m!"Восстановлено {count} пакетов, значения совпали. Банковский конфликт подтверждён"
LEAN
