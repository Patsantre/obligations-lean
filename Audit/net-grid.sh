#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Audit.BookTraceLoanNetFuture
open Obligations.Audit.BookFill.Intake
open OriginTrace Capital Capital.Example

def single (c : Contract) := (Net.read (forms1 ()) c .afterLast).map fun x =>
  (minimum x.query,maximum x.query,x.result.confirmed,x.result.undecided)

def pair (a b d : Nat) : Contract :=
  let c := termsAt day10 6 a (a+200)
  {c with actions := c.actions ++ (termsAt day10 d b (b+200)).actions}

run_cmd do
  unless single (Overlap.sets true) == some (400,400,400,0) &&
      single (Overlap.sets false) == some (300,300,300,0) do throwError "Контрольная пара"
  unless Net.catalogue forms1 (fun _ => false) (fun _ : Bool => ()) Overlap.sets
      .afterLast (fun _ => true) [()] [true,false] do throwError "Поднаборы обращений"
  unless Net.catalogue Activity.forms (fun _ => false) id (fun _ => Activity.bundle)
      .afterLast (fun _ => true) [true,false] [true,false] do throwError "Даты действия"
  unless Net.catalogue Two.twoForms (fun _ => false) (fun _ : Bool => ())
      (fun i => if i then Two.both else Two.alternate) .afterLast (fun _ => true) [()] [true,false] do
    throwError "Распределение между взносами"
  unless Net.catalogue forms1 (fun _ => false) id (fun _ => LinkedCases.mixed)
      .afterLast (fun _ => true) [()] [()] do throwError "Смешанные процедуры"
  let mut count := 0
  for a in [1250,1400,1450,1550,1800] do
    for b in [1250,1400,1450,1550,1600,1800] do
      for d in [5,6,7,8] do
        let c := pair a b d
        let units := (List.range 700).map (fun i => i + 1400)
        let size := fun before => min 500 (units.filter fun i =>
          (a ≤ i && i < a+200) || (decide (d ≤ before) && b ≤ i && i < b+200)).length
        let lo := size 6
        let hi := size 7
        unless single c == some (lo,hi,lo,hi-lo) && Net.test (forms1 ()) c .afterLast do
          throwError "Участки {a} и {b}, день {d}, ожидалось от {lo} до {hi}"
        count := count + 1
  unless Shifted.netGrid do throwError "Проверка 401 распределения"
  for n in List.range 401 do
    let c := Shifted.varying n
    let expected := 700 + min n 100
    let row := Net.read (Shifted.docs ()) c .afterLast
    unless (row.map fun x => (minimum x.query,maximum x.query)) == some (expected,expected) &&
        Net.test (Shifted.docs ()) c .afterLast do throwError "Распределение {n}"
    let later := Future.varying n
    let report := Net.read (Future.docs ()) later .afterLast
    unless (report.map fun x => (minimum x.query,maximum x.query,x.result.confirmed,x.result.undecided))
        == some (expected,expected,expected,0) && Net.test (Future.docs ()) later .afterLast do
      throwError "Будущий взнос, распределение {n}"
  for c in [termsAt day10 1 2000 2300,{LinkedCases.onDate with schedule := [⟨1,2100,.openTerm none⟩]}] do
    if Net.test (forms1 ()) c .afterLast || Net.checkRow (Net.read (forms1 ()) c .afterLast) then
      throwError "Ошибка исходных данных"
  Lean.logInfo m!"Историй с пересечениями {count}, распределений 401 на каждом из двух графиков, каталогов 4, ошибочных входов 2"
LEAN
