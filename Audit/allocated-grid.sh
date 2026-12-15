#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Audit.BookTraceLoanAllocatedGrid
open Obligations.Audit.BookFill.Intake
open OriginTrace Capital Capital.Example
open Capital.Example.Shifted
run_cmd do
  let mut count := 0
  for n in List.range 401 do
    let c := varying n
    let expected := 700 + min n 100
    unless observationAt c == some (expected,expected,expected,0) do
      throwError "Распределение {n}"
    count := count + 1
  unless count == 401 && Capital.Example.Shifted.grid do throwError "Не найдено единое решение"
  unless Allocated.catalogue Activity.forms (fun _ => false) id (fun _ => Activity.bundle)
      .afterLast (fun _ => true) [true,false] [true,false] do throwError "Календарь"
  unless Allocated.catalogue Two.twoForms (fun _ => false) (fun _ : Bool => ())
      (fun b => if b then Two.both else Two.alternate) .afterLast (fun _ => true) [()] [true,false] do
    throwError "Два взноса"
  unless Allocated.catalogue forms1 (fun _ => false) id (fun _ => LinkedCases.mixed)
      .afterLast (fun _ => true) [()] [()] do throwError "Смешанные процедуры"
  for c in [termsAt day10 1 2000 2300,{LinkedCases.onDate with schedule := [⟨1,2100,.openTerm none⟩]}] do
    if Allocated.testOne (forms1 ()) c .afterLast then throwError "Ошибка документов"
  Lean.logInfo m!"Распределений {count}, упорядоченных пар {count*count}, три каталога и два ошибочных документа"
LEAN
