#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Audit.BookTraceLoanLinkedMaturity
open Obligations.Audit.BookFill.Intake
open OriginTrace Capital Capital.Example Capital.Example.LinkedCases

def versions (xs : List Entry) := {mixed with actions := xs}
def later (a b : Nat) : Entry := ⟨1,⟨⟨7,1⟩,.court,⟨a,b⟩⟩⟩
def claim (a b : Nat) : Entry := ⟨1,⟨⟨6,0⟩,.mandatoryPretrialClaim,⟨a,b⟩⟩⟩

run_cmd do
  unless Linked.catalogue Activity.forms (fun _ => false) id (fun _ => Activity.bundle)
      (fun _ => true) [true,false] [true,false] do throwError "Календарь"
  unless Linked.catalogue Two.twoForms (fun _ => false) (fun _ : Bool => ())
      (fun b => if b then Two.both else Two.alternate) (fun _ => true) [()] [true,false] do
    throwError "Два взноса"
  unless Linked.catalogue forms1 (fun _ => false) id (fun _ => mixed)
      (fun _ => true) [()] [()] do throwError "Смешанные процедуры"
  unless sample onDate == some (0,0,200,0) && sample afterDate == some (0,200,200,0) do
    throwError "Граница срока платежа"
  let mut count := 0
  for a in [1250,1400,1450,1550] do
    for b in [1300,1400,1450,1500,1550,1600,1650,1800] do
      for c in [1350,1450,1500,1650] do
        let p := claim a (a+200)
        let x := later b (b+100)
        let y := later c (c+150)
        let n := ((List.range 200).filter fun j =>
          let i := a + j
          1400 ≤ i && ((b ≤ i && i < b+100) || (c ≤ i && i < c+150))).length
        for xs in [[p,x,y],[y,x,p,p]] do
          unless sample (versions xs) == some (n,n,n,0) do
            throwError "Ошибка на участках {a} {b} {c}, ожидалось {n}"
          count := count + 1
  unless count == 256 do throwError "Неполный прогон"
  Lean.logInfo m!"Проверено {count} историй с претензией и двумя обращениями, три каталога и граница срока платежа"
LEAN
