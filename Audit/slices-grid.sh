#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderUnitExample
open Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Slices

def offersFor (id : String) : List (Offer String) :=
  (List.range 4).bind fun l => (List.range (4-l)).bind fun size =>
    (List.range 3).map fun t => ⟨("D","S"),l,l+size+1,⟨id,id,⟨5,t⟩⟩⟩

def earliest (xs : List (Offer String)) (u : Nat) :=
  let ys := xs.filter fun x => x.lo ≤ u && u < x.hi
  let t := ys.foldl (fun k x => min k x.title.time.withinDay) 3
  (ys.filter fun x => x.title.time.withinDay == t).map (fun x => x.title.deal)

run_cmd do
  let mut count := 0
  let mut ties := 0
  let mut full := 0
  for x in offersFor "A" do
    for y in offersFor "B" do
      for z in offersFor "C" do
        let xs := [x,y,z]
        let answer := (List.range 4).map (earliest xs)
        let good := answer.all fun r => r.length ≤ 1
        let covers := (answer.filter (· == ["A"])).length == x.hi - x.lo
        unless verify xs [] (fun _ => 4) == good &&
            verify [z,x,y,x] [x] (fun _ => 4) == (good && covers) do
          throwError "Расхождение при проверке порядка {count}"
        if good then
          let paid : List Obligations.Subsidiary.Portion := [⟨1,3⟩,⟨2,3⟩,⟨1,3⟩]
          for a in xs do
            let n := (answer.filter (· == [a.title.deal])).length
            unless acquired [z,x,y,x] a.debt a.title ⟨0,4⟩ == n do
              throwError "Расхождение в сумме {count}"
            let due := ([0,3].filter fun u => earliest xs u == [a.title.deal]).length
            unless live xs x.debt a.title paid ⟨0,4⟩ == due do
              throwError "Расхождение после погашения {count}"
          unless kept xs x.debt ⟨0,4⟩ == (answer.filter List.isEmpty).length do
            throwError "Расхождение в свободной части {count}"
          if covers then full := full + 1
        else ties := ties + 1
        count := count + 1
  Lean.logInfo m!"Троек {count}, неразрешённых совпадений {ties}, первая заявка сохранена целиком при едином порядке {full}"
  let delta : Obligations.Audit.BookFill.ChargeTests.Observed := ⟨0,by decide⟩
  let mut compatible := 0
  for start in List.range 852 do
    for early in [true,false] do
      let result := run delta 150 (posted early start)
      let want := early && 300 ≤ start && start + 150 ≤ 800
      unless result == some want do throwError "Ошибка в распределении при {start} и {early}"
      if want then compatible := compatible + 1
  Lean.logInfo m!"Из 1704 вариантов погашения совместимы {compatible}"
LEAN
