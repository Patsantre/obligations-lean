#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Audit.BookTraceMarkTime
open Obligations.Audit.BookFill.Intake.OriginTrace
open Obligations.Audit.BookFill.Intake.OriginTrace.Compare

def acceptPair (m : Bool → Marking) (mode : Detail) :=
  testMarks form (fun _ => false) origin m mode (fun _ => true) [()] [false,true]

def shifted (a b : Nat) : Marking :=
  ⟨1,⟨.fixed,10⟩,[row a,row b]⟩

run_cmd do
  for mode in [Detail.none,.portions,.dated] do
    unless acceptPair plan mode == decide (mode ≠ .none) do
      throwError "Сбой при сравнении частей"
    unless acceptPair datedPlan mode == decide (mode = .dated) do
      throwError "Сбой при сравнении дат"
  let mut count := 0
  for a in [0,1,50,100,199,200,201,250,300] do
    for b in [0,1,50,100,199,200,201,250,300] do
      let m := shifted a b
      let rev := shifted b a
      let expected := 200 + min 200 (max a b - min a b)
      let x := evaluateMarks (form ()) m 500
      let y := evaluateMarks (form ()) rev 500
      unless x.confirmed == expected && x.undecided == 0 && x == y && sameDetail .dated m rev do
        throwError "Ошибка объединения {a} {b}"
      count := count + 1
  let malformed : Marking := ⟨1,⟨.fixed,10⟩,[⟨⟨6,0⟩,.court,⟨100,99⟩⟩]⟩
  if acceptPair (fun _ => malformed) .dated then throwError "Принят обратный интервал"
  Lean.logInfo m!"Число проверенных пар частей {count}, 6 сравнений режимов и отказ для обратного интервала"
LEAN
