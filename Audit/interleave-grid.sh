#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderMixedInterUniversal
import Audit.BatchSettlementTests
open Obligations Obligations.Audit Obligations.Audit.BookFill
open Sales.Timed.OrderAudit.Timeline Sales.Timed.OrderAudit.Timeline.Mixed
open Proceedings Interleave
open BatchSettlementTests (start pay)
open BatchLiabilityTests (seen first)
set_option maxHeartbeats 260000000
set_option maxRecDepth 8192

def ticket (n amount : Nat) : Ticket String := ⟨n,⟨⟨3,0⟩,pay (.atPayment .first) amount⟩⟩
def decisionA := decision "А" ⟨3,0⟩ ⟨1,0⟩
def settle (xs : List (Nat × Nat)) : Nat × Nat × Nat := Id.run do
  let mut left := 1000
  let mut a := 0
  let mut b := 0
  for (i,n) in xs do
    let amount := min left n
    left := left - amount
    if i == 1 then a := amount
    if i == 2 then b := amount
  return (a,b,1000-left-a-b)

def allocation (rs : Lines String) (out : Setoff.Result String) :=
  let amount := fun id => BatchPayments.sum (fun z => if z.1.number == id then z.2.1.total else 0) rs
  (amount 1,amount 2,out.applied "А")

def arrangeEvents (r : Relation) : List Event → Relation
  | [] => r
  | x :: xs => arrangeEvents (prioritize [(x,x)] r) xs

theorem orderedEvents (r : Relation) (ok : Linear r) (xs : List Event) :
    Linear (arrangeEvents r xs) := by
  induction xs generalizing r with
  | nil => exact ok
  | cons x _ ih => exact ih _ (priority_linear [(x,x)] r ok)

def eventsFor (a b : Ticket String) (order : List Nat) :=
  order.map fun i => if i == 1 then point a else if i == 2 then point b else decisionA

def legal (a b : Ticket String) (order : List Nat) :=
  clocked (arrangeEvents (clocked numeric) (eventsFor a b order))
theorem chronologicalGrid (a b : Ticket String) (order : List Nat) :
    chronological (legal a b order) :=
  Sales.Timed.OrderAudit.Timeline.ordered (orderedEvents _ fallback _)

run_cmd do
  let mut count := 0
  for x in [1,300,700,800,1000,1200] do
    for y in [1,200,300,400,700,1001] do
      let a := ticket 1 x
      let b := ticket 2 y
      let mut known := []
      for order in [[1,2,3],[1,3,2],[2,1,3],[2,3,1],[3,1,2],[3,2,1]] do
        let expected := settle (order.map (fun i => (i,if i == 1 then x else if i == 2 then y else 300)))
        let test := fun rs out => allocation rs out == expected &&
          (out.remaining BatchLiabilityTests.query.key seen).toOption == some (1000-x-y-300)
        let actual := TimedReplay.run [first] seen start 2 [] [b,a] test
        unless actual.run (legal a b order) do
          throwError "Платежи {x}, {y}, порядок {order}, ожидалось {repr expected}"
        known := expected :: known
        count := count + 1
      let excess := fun rs out => !(known.contains (allocation rs out))
      let alternative := TimedReplay.examineRoute [first] seen start [a,b] excess
      if solve (fun _ : Unit => alternative) [()] then
        throwError "Найден посторонний исход при платежах {x}, {y}"
  unless count == 216 do throwError "Неполный перебор"
  Lean.logInfo "Сверены 216 распределений с независимым расчётом, в 36 задачах исключены лишние исходы"
LEAN
