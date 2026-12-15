#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Audit.BookTraceLoanDueReadings
open Obligations.Audit.BookFill.Intake
open OriginTrace Capital Capital.Example

def inspectDue (f : Desk.Form String Nat) (c : Contract) :=
  (Due.observe f c).map fun x => (minimum x.query,maximum x.query,x.result.confirmed,x.result.undecided)

def second (d : Nat) : Contract :=
  {Future.splitDue with actions := [⟨2,⟨⟨d,0⟩,.court,⟨100,400⟩⟩⟩]}


def routes : List (Obligations.Surety.Route × Obligations.Surety.DemandFacts × Bool × Nat) :=
  [(.solidary,{directlyRecoverable := 150},true,0),
   (.subsidiary,{reply := .pending},false,0),
   (.subsidiary,{reply := .refused,directlyRecoverable := 150},true,150),
   (.subsidiary,{reply := .reasonableTimeExpired,directlyRecoverable := 800},true,800),
   (.agreedOrder,{},false,0),(.agreedOrder,{agreedConditionsMet := true},true,0)]

run_cmd do
  let f := forms1 ()
  unless testCash forms1 (fun _ => false) [()] (fun _ => true) &&
      testCash Future.docs (fun _ => false) [()] (fun _ => true) &&
      testCash Shifted.docs (fun _ => false) [()] (fun _ => true) do throwError "Исходная модель"
  for c in [LinkedCases.onDate,Timing.project .fromLast LinkedCases.onDate] do
    unless inspectDue f c == some (200,200,200,0) do throwError "Последний день"
  unless inspectDue f (Timing.project .afterLast LinkedCases.onDate) == some (0,0,0,0) do
    throwError "Строго после дня исполнения"
  for d in [1,5,6,7,8,10,11] do
    unless inspectDue (Future.docs ()) (second d) == some (0,0,0,0) do throwError "Будущий взнос {d}"
  for c in [termsAt day10 1 2000 2300,{LinkedCases.onDate with schedule := [⟨1,2100,.openTerm none⟩]}] do
    if Due.ready f c || (Due.observe f c).isSome then throwError "Недопустимый документ"
  let mut totalCases := 0
  for a in [0,1300,1400,1500,1900,2100,2300] do
    for b in [0,1400,1550,2100,2101] do
      for d in [0,1,2,6,7,8] do
        let c := termsAt day10 d a b
        let ok := a ≤ b && b ≤ 2100
        unless Due.ready f c == ok && Net.checkRow (Due.observe f c) == ok do
          throwError "Допуск {a}–{b}, день {d}"
        if ok then
          for r in [Timing.Reading.afterLast,Timing.Reading.fromLast] do
            let p := Timing.project r c
            unless Due.ready f p && Net.checkRow (Due.observe f p) do throwError "Фильтр {d}"
        totalCases := totalCases + 1
  let some x := Replay.capture LinkedCases.afterDate f | throwError "Нет займа"
  let mut count := 0
  for (route,demand,ready,direct) in routes do
    for limit in [none,some 1000,some 1200,some 1500] do
      for active in [true,false] do
        for cover in [true,false] do
          let terms := {x.loan.terms with route := route, totalPaymentLimit := limit, activeOn := fun _ => active, covers := fun _ => cover}
          let l := {x.loan with terms := terms}
          for n in [0,1,149,150,151,350,500,700,1000] do
            let raw := if ready && active && cover then n-direct else 0
            let expected := limit.elim raw fun k => min raw (k-1000)
            unless Due.payable l x.date demand n == expected &&
                (Net.assess l x.date demand ⟨n,0⟩).toOption == some expected do
              throwError "Расчёт {count}, сумма {n}, ожидалось {expected}"
            count := count + 1
  for n in List.range 401 do
    let expected := 700 + min n 100
    for (doc,c) in [(Future.docs (),Future.varying n),(Shifted.docs (),Shifted.varying n)] do
      unless inspectDue doc c == some (expected,expected,expected,0) do throwError "Распределение {n}"
  Lean.logInfo m!"Входов {totalCases}, проверено {count} расчётов, 802 распределения, 7 дат будущего взноса, обе трактовки дня исполнения и два ошибочных документа"
LEAN
