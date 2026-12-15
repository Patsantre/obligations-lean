#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Audit.BookTraceLoanAtlasExample
open Obligations.Audit.BookFill.Intake
open OriginTrace Capital Capital.Example
open Obligations.Surety.Deadline

def options : List Protected := [⟨0,200⟩,⟨0,0⟩,⟨0,49⟩,⟨50,0⟩,⟨50,100⟩,
  ⟨100,0⟩,⟨150,0⟩,⟨150,50⟩,⟨199,30⟩,⟨200,0⟩,⟨201,0⟩]

def admitted (p : Protected) (n : Nat) :=
  decide (p.confirmed ≤ n ∧ n ≤ p.confirmed + p.undecided)

def execute (r : Atlas.Reading) (obs : Bool → Protected) (xs : Bool → Atlas.Input)
    (x : Atlas.Input) := Atlas.decideRange forms1 Compare.locked Compare.cash [()]
  Compare.atDoc xs obs [false,true] r () x

run_cmd do
  let d := Compare.entry true
  let a := Compare.entry false
  let bad : Atlas.Input := ⟨termsAt day10 1 2000 2300,some .afterLast,.detailed⟩
  let obs := Compare.observation
  unless execute .full obs Compare.entry d == .interval 150 150 &&
      execute .full obs Compare.entry a == .interval 50 50 &&
      execute .interval obs Compare.entry d == .conflict do throwError "Закреплённые суммы"
  unless execute .full obs (fun _ => bad) a == .evidence &&
      execute .full obs Compare.entry bad == .target &&
      Atlas.decideRange forms1 Compare.locked (fun _ => false) [()] Compare.atDoc
        Compare.entry obs [false,true] .full () d == .archive do throwError "Отказы"
  let span := fun (b : Bool) => if b then Protected.mk 50 80 else Protected.mk 80 70
  unless execute .full span Compare.entry d == .interval 50 130 &&
      execute .interval span Compare.entry d == .interval 80 130 do throwError "Общий диапазон"
  let mut count := 0
  for x in options do
    for y in options do
      for r in [Atlas.Reading.full,.interval] do
        let p := fun (b : Bool) => if b then y else x
        let u := Atlas.project r ∘ Compare.query
        let pool := List.range 201
        let first := pool.filter (admitted x)
        let good := fun n => if r == .full then !first.isEmpty && admitted y n
          else admitted x n && admitted y n
        let expected := pool.filter good
        for js in [[false,true],[true,false,true]] do
          let yes := Atlas.check u p js
          let z := Atlas.bounds u p js (u true)
          let found := pool.filter fun n => yes && decide (z.1 ≤ n ∧ n ≤ z.2)
          unless found == expected && yes == !expected.isEmpty &&
              (!yes || (z.1 ≤ z.2 && z.2 ≤ 200)) do throwError "Расхождение {count}"
          count := count + 1
  Lean.logInfo m!"Сопоставлений с перебором 201 суммы — {count}. Пройдены 8 проверок по документам."
LEAN
