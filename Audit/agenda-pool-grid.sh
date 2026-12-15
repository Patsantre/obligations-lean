#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaReturnTests
open Obligations Obligations.Audit Obligations.Audit.BookFill
open Sales.Timed.OrderAudit.Timeline Sales.Timed.OrderAudit.Timeline.Mixed
open Proceedings Interleave TimedReplay.Against TimedReplay.Against.Pool
open TimedReplay.Against.Pool.Examples
set_option maxHeartbeats 950000000
set_option maxRecDepth 8192
open Live.Split
open Live.Split.Round
open Live.Split.Round.Agenda
open Live.Split.Round.Agenda.Funds
open Live.Split.Round.Agenda.Funds.Checks (bill established)
open Cases412 (day)
run_cmd do
  let mut count := 0
  for x in [1,100,250,450,599,600] do
    for y in [1,100,200,300,499,650] do
      for cap in [1,100,200,250] do
        let f := Agenda.Examples.file [(3,Cases.claim 10 "Н" cap),(2,Cases.wire 10 "Н" "Н" y),
          (1,Cases.sold 10 "Н" "В" x)]
        let a := extra (day 10) 31 1
        let b := extra (day 10) 32 2
        let c := extra (day 10) 33 3
        for order in [[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]] do
          let mut left := 600
          let mut sale := 0
          let mut credited := 0
          let mut used := 0
          for e in order do
            if e == a then
              sale := min x left
              left := left-sale
            if e == b then
              credited := min y left
              left := left-credited
            if e == c then
              used := min 200 (min cap left)
              left := left-used
          let test := fun w : Round.Journal String =>
            Cases.amounts w left sale && Cases.paid w == [(credited,0,y-credited)] &&
              Cases.postedTo w "Н" == some used
          let accepted := Agenda.Examples.run f order (fun _ => true)
          if accepted != decide (0 < sale) || (accepted && !Agenda.Examples.run f order test) then
            throwError "порядок {x} {y} {cap} {order.map Prod.snd} {sale} {credited} {used}"
          count := count+1
  Lean.logInfo m!"Проверено {count} порядков"
  let mut n := 0
  for x in [0,1,50,175,300,349,350] do
    for y in [0,1,50,175,300,349,350] do
      for z in [1,50,99,100,101] do
        let v := established {redirected := x,refund := y,excess := 100}
        let xs := (if x > 0 then [bill .redirected "В" x 0] else []) ++
          (if y > 0 then [bill .refund "Д" y 1] else []) ++ [bill .excess "Д" z 2]
        let es := [Agenda.Examples.letterAt,Agenda.Examples.pay]
        let valid := Funds.Checks.test es v xs (fun _ => true)
        if valid != decide (x+y ≤ 350 ∧ z ≤ 100) then throwError "допуск {x} {y} {z}"
        if valid && !Funds.Checks.test es v xs (fun a =>
            outstanding a.ledger == 600-x && due a.ledger.claims == 100-z &&
            a.retained == 350-x-y && a.ledger.paid == x+y+z) then throwError "остатки {x} {y} {z}"
        n := n+1
  Lean.logInfo m!"Проверено {n} распределений поступлений"
LEAN
