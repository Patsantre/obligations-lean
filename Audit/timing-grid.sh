#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Audit.BookTraceLoanTimingSplit
import Audit.BookTraceLoanCapacityTotal
open Obligations.Audit.BookFill.Intake
open OriginTrace Capital Capital.Example Capital.Example.LinkedCases
open Capital.Example.Shifted
def varying (n : Nat) : Contract :=
  {splitDue with allocation := fun i =>
    match i with
    | 0 => [(1,300)]
    | 1 => [(1,100)]
    | _ => [(1,1000-n),(2,n)]}

def dayPair (r : Timing.Reading) :=
  Timing.catalogue forms1 (fun _ => false) (fun _ : Bool => ())
    (fun b => if b then afterDate else onDate) r (fun _ => true) [()] [true,false]

def splitCheck (c : Contract) :=
  Timing.check docs (fun _ => false) id (fun _ => c) .afterLast (fun _ => true) [()] [()]

run_cmd do
  unless dayPair .afterLast && !dayPair .fromLast do throwError "Различие по дню платежа"
  unless splitCheck oldest && !splitCheck splitDue do throwError "Распределение по взносам"
  let malformed := termsAt day10 1 2000 2300
  let undated := {onDate with schedule := [⟨1,2100,.openTerm none⟩]}
  for c in [malformed,undated] do
    if Timing.testOne .afterLast (forms1 ()) c then throwError "Не проверен исходный документ"
  let mut count := 0
  for n in List.range 401 do
    let c := varying n
    let expected := 700 + min n 100
    unless inspect c == some (700,700,expected,0) do throwError "Распределение {n}"
    count := count + 1
  let mut dates := 0
  for d in List.range 9 do
    for a in [1200,1350,1400,1500,1900] do
      let c := termsAt day10 d a (a+200)
      for r in [Timing.Reading.afterLast,.fromLast] do
        let hit := decide (1 < d) || (d == 1 && decide (r = .fromLast))
        let p := Timing.project r c
        unless p.actions.length == (if hit then 1 else 0) &&
            p.actions.length + (Timing.excluded r c).length == 1 do throwError "Утрата обращения"
        let mismatch := d == 1 && hit && 1400 < a+200
        unless Timing.testOne r (forms1 ()) c == !mismatch do throwError "День {d}, начало {a}"
        dates := dates + 1
  Lean.logInfo m!"Проверено распределений {count}, случаев по датам {dates}, два дефекта документов"
LEAN
