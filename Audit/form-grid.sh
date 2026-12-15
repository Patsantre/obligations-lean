#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Audit.BookIntakeCompact
open Obligations.Audit.BookFill.Intake Obligations.Audit.BookFill.Intake.Examples
open Obligations.Audit.BookReadings

def docs (n : Nat) (a b : Int) (i : Bool) := Desk.input (strip (pair n a b i)) 0

def duplicate (i : Bool) :=
  let z := docs 15 17 17 i
  let t := z.till
  let w := t.file.wires
  z.replaceTill {t with file := {t.file with wires := {w with rows := w.rows ++ w.rows}}}

run_cmd do
  if Desk.check duplicate (fun _ => false) sarbash [false,true] then throwError "Принята повторная проводка"
  if Desk.check (docs 15 17 17) (fun _ => false) plenum54 [false,true] then throwError "Подмена трактовки"
  for i in [false,true] do
    unless (Desk.readForm (missing (15,i))).isNone do throwError "Принята отсутствующая проводка"
  for b in [invalidLoss,invalidActor,invalidAward,invalidSplit] do
    let bad := fun i => {docs 15 17 17 i with bank := b}
    if Desk.check bad (fun _ => false) sarbash [false,true] then throwError "Приняты непригодные документы банка"
  for fixed in [false,true] do
    let mut count := 0
    for n in [12,15,16,17,39] do
      for a in [-1,0,17,18,30,31] do
        for b in [-1,0,17,18,30,31] do
          let files := docs n a b
          let pass := Desk.check files (fun _ => fixed) sarbash [false,true]
          let fast := Desk.compact files (fun _ => fixed) sarbash [false,true]
          unless fast == pass do throwError "Расхождение при сокращённой проверке {fixed}, {n}, {a}, {b}"
          unless pass == (verdict fixed n a b).isNone do throwError "Расхождение {fixed}, {n}, {a}, {b}"
          count := count + 1
    Lean.logInfo m!"Полный ввод. Закрепление {fixed}. Проверено {count} пар, расхождений нет"
LEAN
