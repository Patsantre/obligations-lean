#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderMixedResults
open Obligations Obligations.Audit.BookFill.Sales
open Timed.OrderAudit Timed.OrderAudit.Timeline Timed.OrderAudit.Timeline.Mixed
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

-- Четыре ранга поступления, уступки, платежа и доставки заявления.
def ranks := (List.range 4).bind fun i => (List.range 4).bind fun j =>
  (List.range 4).bind fun a => (List.range 4).filterMap fun b =>
    if i != j && i != a && i != b && j != a && j != b && a != b then
      some (i,j,a,b)
    else none

def compatible (x y i j : Nat) := x == y || decide (x < y) == decide (i < j)
def brute (x y u v gross used : Nat) (left right : Bool) :=
  ranks.any fun (i,j,a,b) =>
    compatible x y i j && compatible x u i a && compatible x v i b &&
    compatible y u j a && compatible y v j b && compatible u v a b &&
    (if i < j then 900 else 0) == gross && (if b < a then 3 else 0) == used &&
    decide (i < a) == left && decide (b < j) == right

def problem (x y u v gross used : Nat) (left right : Bool) : Nat → Constraint :=
  let lot : Lot := ⟨7,⟨5,x⟩,900⟩
  let d : Offset := ⟨⟨7,⟨5,u⟩,8⟩,⟨5,v⟩,"A",⟨5,7⟩,3,3,.firstThen .first⟩
  let posted := original (cash lot)
  let deal := original (assignment ⟨5,y⟩ 7)
  fun k => match k with
  | 0 => posting ⟨[lot],⟨5,y⟩,comparison ⟨5,y⟩ 7,gross⟩
  | 1 => d.observe (fun b => decide (b.applied = used))
  | 2 => if left then prior posted d.paid else prior d.paid posted
  | _ => if right then prior d.notice deal else prior deal d.notice

open Chain
-- Для двух платежей с приоритетом первого долга и двух заявлений
-- независимо считаем остаток первого долга и объём зачёта.
def checkBook (x y u v : Nat) : Bool := _root_.Id.run do
  let entries : List Chain.Entry :=
    [.pay ⟨7,⟨5,x⟩,3⟩ (.firstThen .first),.pay ⟨8,⟨5,y⟩,2⟩ (.firstThen .first),
      .offset ⟨5,u⟩ "A" 2,.offset ⟨5,v⟩ "B" 3]
  let start : State := ⟨⟨6,7⟩,4,0,0⟩
  let mut expected := []
  for (i,j,a,b) in ranks do
    if compatible x y i j && compatible x u i a && compatible x v i b &&
        compatible y u j a && compatible y v j b && compatible u v a b then
      let mut balance := 6
      let mut used := 0
      for k in List.range 4 do
        if k == i || k == j then
          balance := balance - (if k == i then 3 else 2)
        else
          let credited := min balance (min (4 - used) (if k == a then 2 else 3))
          balance := balance - credited
          used := used + credited
      expected := (balance,used) :: expected
  let ys := spectrum (fun _ : Unit => prior (extra ⟨0,0⟩ 0 0) (extra ⟨1,0⟩ 0 0)) []
    (readBook (entries.reverse ++ entries) start)
  let pairs := ys.filterMap fun v => match v with
    | .settled s => some (s.debts.first,s.used)
    | _ => none
  unless pairs.length == ys.length && expected.all (fun e => pairs.contains e) &&
      pairs.all (fun p => expected.contains p) do return false
  for n in List.range 6 do
    let matchesLedger := fun s : State => s.used == n && expected.contains (s.debts.first,n) &&
        s.counter == 4 - n && s.unused == 0 && s.debts.first + s.debts.second + n == 8
    let accepts := fun xs => solve (fun _ : Unit => sparse (Chain.review xs start matchesLedger)) [()]
    let want := expected.any (fun t => t.2 == n)
    unless accepts entries == want && accepts (entries.reverse ++ entries) == want do return false
    let rejects := fun s : State => !(expected.contains (s.debts.first,s.used))
    if n == 0 && solve (fun _ : Unit => sparse (Chain.review entries start rejects)) [()] then return false
  return true

run_cmd do
  unless ranks.length == 24 do throwError "Неполный перебор"
  let mut count := 0
  let mut good := 0
  for x in List.range 3 do
    for y in List.range 3 do
      for u in List.range 3 do
        for v in List.range 3 do
          unless checkBook x y u v do throwError "Книга {x} {y} {u} {v}"
          for gross in [0,900] do
            for used in [0,1,3] do
              for left in [false,true] do
                for right in [false,true] do
                  let want := brute x y u v gross used left right
                  let rules := problem x y u v gross used left right
                  unless solve rules [0,1,2,3] == want && solve rules [3,0,1,2,0] == want do
                    throwError "Ошибка {x} {y} {u} {v} {gross} {used} {left} {right}"
                  count := count + 1
                  if want then good := good + 1
  unless count == 1944 do throwError "Не все задачи проверены"
  Lean.logInfo m!"Всего задач {count}, из них допустимых {good}. Сверены 24 порядка и 81 вариант отметок для двух платежей и двух заявлений с копиями."
LEAN
