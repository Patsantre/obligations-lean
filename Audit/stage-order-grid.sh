#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Audit.BookOrderMixedStageTests
open Obligations Obligations.Audit Obligations.Audit.BookFill
open Sales.Timed.OrderAudit.Timeline.Mixed Proceedings
open BatchLiabilityTests (price duty)
set_option maxHeartbeats 65000000
set_option maxRecDepth 8192

def advance : Security.Installments String String :=
  ⟨"возврат","К","Д",0,500,[⟨1,100⟩,⟨3,150⟩,⟨5,250⟩],by decide,[]⟩
def baseBook : Discharge.Book String String :=
  {duties := [duty "поставка" price,duty "аванс" advance]}
def instruction (day cap : Nat) : Setoff.Notice String :=
  {BatchLiabilityTests.first with delivery := .received day,limit := some cap,active := Setoff.Claim.ofInstallments "аванс" "рубль" advance}
def required (day cap known : Nat) : List (Nat × Nat × Nat) := Id.run do
  let mut left := cap
  let mut expected := []
  for (due,n) in [(1,100),(3,150),(5,250)] do
    if max due day ≤ known && left > 0 then
      expected := expected ++ [(due,max due day,min left n)]
      left := left - n
  return expected

run_cmd do
  let mut count := 0
  for day in [1:7] do
    for known in [1:8] do
      for cap in [0,1,99,100,101,249,250,251,499,500,501] do
        let n := instruction day cap
        let want := required day cap known
        let good := acceptResult (P := String) fun out =>
          (out.entries.map fun m => (m.effective.day,m.decision.day,m.units)) == want
        let check := fun test => solve (fun _ : Unit =>
          sparse (Proceedings.check baseBook [n,n] ⟨known,0⟩ test)) [()]
        unless check good && !(check (fun y => !(good y))) do
          throwError "Доставка {day}, срез {known}, лимит {cap}, ожидаемые строки {want}"
        count := count + 1
  unless count == 462 do throwError "Неполная проверка дат"
  Lean.logInfo m!"Проверено {count} сочетаний доставки, даты осведомлённости и лимита при трёх сроках"

-- Ранги поступления, уступки, доставки А, решения А, доставки Б и решения Б.
def ranks : List (Nat × Nat × Nat × Nat × Nat × Nat) := Id.run do
  let mut seen := []
  let all := List.range 6
  for p in all do
    for t in all.erase p do
      for a in (all.erase p).erase t do
        for x in ((all.erase p).erase t).erase a do
          for b in (((all.erase p).erase t).erase a).erase x do
            for y in ((((all.erase p).erase t).erase a).erase x).erase b do
              seen := (p,t,a,x,b,y) :: seen
  return seen

def brute (early : Bool) (aCap bCap : Nat) :=
  ranks.filterMap fun (p,t,a,x,b,y) =>
    if decide (p < t) == early && a < x && b < y && x < p && t < b then
      some (if x < y then (min 500 aCap,min (500-aCap) bCap)
        else (min (500-bCap) aCap,min 500 bCap))
    else none

run_cmd do
  unless ranks.length == 720 && ranks.eraseDups.length == 720 do throwError "Перестановки"
  let mut count := 0
  for early in [true,false] do
    for aCap in [1,200,300,500,600] do
      for bCap in [1,200,300,500,600] do
        let expected := (brute early aCap bCap).eraseDups
        let a := Cases.atSale "А" aCap
        let b := Cases.atSale "Б" bCap
        let test := Cases.trial early [b,a,b]
        for (x,y) in expected do
          unless test (Cases.sums x y) == some true do throwError "Потерян исход {x}, {y}"
        let unexpected := fun z => !(expected.any (fun (x,y) => Cases.sums x y z))
        unless test unexpected == some false do throwError "Лишний исход {early}, {aCap}, {bCap}"
        count := count + 1
  unless count == 50 do throwError "Неполная проверка конкуренции"
  Lean.logInfo m!"Сверено {count} задач по всем 720 перестановкам шести событий"
LEAN
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Audit.BookOrderMixedStageTests
import Audit.BookOrderMixedStageLimit
open Obligations Obligations.Audit Obligations.Audit.BookFill
open Sales.Timed.OrderAudit
open Sales.Timed.OrderAudit.Timeline.Mixed Proceedings
open ChargeTests BookSanctionTests
open BatchLiabilityTests (seen)
open BatchSettlementTests (start)
set_option maxHeartbeats 6000000
def usingRules (js : List Nat) :=
  let constraints := fun j : Nat =>
    if j = 100 then prior Examples.transfer Examples.transfer else Cases.order (j % 2 == 0)
  diagnose ["А","Б"] Cases.amount start [Cases.a,Cases.b] seen
    (eventFile policy Cases.d true true).journal (receipts true) one (fun _ _ => true)
    constraints [()] js
run_cmd do
  for (js,expected) in [([],Verdict.disagreement),([0],.disagreement),([0,1],.uniform),
      ([99,0,1,1],.uniform),([0,1,100],.noOrder),([100,0,1,101],.noOrder)] do
    let got := usingRules js
    unless got == some expected do throwError "При {js} получено {repr got}, ожидалось {repr expected}"
  Lean.logInfo "Расхождение, согласие и отсутствие порядка при шести вариантах расширения"
LEAN
