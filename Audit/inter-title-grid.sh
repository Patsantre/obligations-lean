#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderMixedInterHolderTests
import Audit.BatchSettlementTests
open Obligations Obligations.Audit Obligations.Audit.BookFill
open Sales.Timed.OrderAudit.Timeline Sales.Timed.OrderAudit.Timeline.Mixed
open Proceedings Interleave
open BatchSettlementTests (start pay)
open BatchLiabilityTests (seen first)
set_option maxHeartbeats 260000000
set_option maxRecDepth 8192

def arrangeEvents (r : Relation) : List Event → Relation
  | [] => r
  | x :: xs => arrangeEvents (prioritize [(x,x)] r) xs

theorem orderedEvents (r : Relation) (ok : Linear r) (xs : List Event) :
    Linear (arrangeEvents r xs) := by
  induction xs generalizing r with
  | nil => exact ok
  | cons x _ ih => exact ih _ (priority_linear [(x,x)] r ok)

open TimedReplay.Titles Trial
def legal (xs : List Event) := clocked (arrangeEvents (clocked numeric) xs)
theorem chronology (xs : List Event) : chronological (legal xs) :=
  Sales.Timed.OrderAudit.Timeline.ordered (orderedEvents _ fallback _)
run_cmd do
  let mut count := 0
  let mut accepted := 0
  for x in [1,299,300,301,399,400,699,700,701,1000,1001] do
    let a := ExamplesPay.ticket 10 x
    let u := point a
    let v := ExamplesPay.decl
    for (order,priorSum) in [([move,u,v],0),([move,v,u],0),([u,move,v],x),
        ([v,move,u],300),([u,v,move],x+300),([v,u,move],x+300)] do
      for lo in [0,299,300,301,399,400,699,700,701,999] do
        let n := 1000 - max lo (x+300)
        let expected := decide (priorSum ≤ lo ∧ 0 < n)
        let f := Trial.file [sale lo 1000 "К" "Н"]
        let c := TimedReplay.Titles.check [first] seen start [a] f tag [claim lo 1000 n]
        let got := c.run (legal order)
        unless got == expected do
          throwError "Платёж {x}, до сделки {priorSum}, начало {lo}, остаток {n}, получено {got}"
        if got then accepted := accepted + 1
        count := count + 1
  unless count == 660 do throwError "Неполный перебор"
  Lean.logInfo m!"Проверено {count}, подтверждено {accepted}, отклонено {count-accepted}"
LEAN
