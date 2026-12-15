#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Audit.BookTraceLoanEntryGap
open Obligations.Surety.Deadline
open Obligations.Audit.BookFill.Intake.OriginTrace
open Capital Capital.Example Capital.Normal

def direct (u : Band) (xs : List Band) :=
  ((List.range u.past).filter fun i =>
    u.first ≤ i && xs.any (fun x => x.first ≤ i && i < x.past)).length

def representative (c : Capital.Contract) :=
  Normal.screen forms1 (fun _ => false) (fun _ : Unit => ()) (fun _ => c)
    .full .byTermAndPayment (fun _ => true) [()] [()]

run_cmd do
  let mut count := 0
  let values := [0,1,2,3,5,8]
  let bands := values.bind fun a => values.map fun b => Band.mk a b
  for u in [Band.mk 0 0,⟨1,5⟩,⟨0,8⟩,⟨5,3⟩] do
    for a in bands do
      for b in bands do
        let expected := direct u [a,b]
        unless coveredUnits u [a,b] == expected && coveredUnits u [b,a,a,b] == expected do
          throwError "Нарушена длина объединения {count}"
        count := count + 1
  let big := 18446744073709551616
  unless coveredUnits ⟨big,big+500⟩ [⟨big+10,big+210⟩,⟨big+200,big+600⟩] == 490 do
    throwError "Ошибка на большой сумме"
  unless snapshot copy == some (200,400,⟨200,0⟩) && snapshot (clean copy) == some (200,200,⟨200,0⟩) do
    throwError "Потерян пример двойного учёта"
  let mut pairs := 0
  for d in [3,5,6,7,8] do
    for a in [1100,1300,1400,1500,1600] do
      let c := termsAt day10 d a (a+200)
      let other := (termsAt day10 6 1400 1600).actions
      let l := {c with actions := c.actions ++ other}
      let r := {c with actions := other ++ c.actions ++ other ++ c.actions}
      unless representative l == representative r && representative l do
        throwError "Несогласованные результаты на дне {d} для {a}"
      pairs := pairs + 1
  Lean.logInfo m!"Проверено {count} объединений и {pairs} пар историй с повторами и перестановками"
LEAN
