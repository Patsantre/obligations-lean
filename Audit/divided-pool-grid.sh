#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderMixedInterAgainstPoolLiveSplitTests
open Obligations Obligations.Audit Obligations.Audit.BookFill
open Sales.Timed.OrderAudit.Timeline Sales.Timed.OrderAudit.Timeline.Mixed
open Proceedings Interleave TimedReplay.Against TimedReplay.Against.Pool
open TimedReplay.Against.Pool.Examples
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
open Live.Split
open Live.Split.Scenarios (sell pay chain)
run_cmd do
  let mut count := 0
  for lo in [0,50,100,150,200,299,400,699] do
    let f := paidAfter lo (lo+300)
    for x in [1,100,150,350,499,500,600,700] do
      for n in [1,50,100,200,499,600,800] do
        for y in [1,99,150,400,700] do
          let first := min 600 x
          let cash := min first n
          let second := min y (first-cash)
          let valid := Live.Split.Scenarios.test f (chain x n y) fun r =>
            amount "Н" r.sheet == 600-first && amount "В" r.sheet == first-cash-second &&
            amount "Г" r.sheet == second && Live.size (r.sheet.past.map Live.Mark.part) == 400+cash
          if valid != decide (cash < first) then throwError "остатки {lo} {x} {n} {y}"
          count := count + 1
    for d in [1,2,3,4,5,6,7,8,9,10,11,12] do
      for num in [:d+2] do
        let valid := Live.Split.Scenarios.test f [sell "Н" "Г" 8 (.fraction num d)] fun r =>
          amount "Г" r.sheet * d == 600*num && amount "Г" r.sheet + amount "Н" r.sheet == 600 &&
          (List.range 1000).all (fun u =>
            let openUnit := (min 100 lo ≤ u ∧ u < lo) ∨ (lo+300 ≤ u ∧ 400 ≤ u)
            let rank := if u < lo then u-100 else u-400
            Live.hits u (owned "Г" r.sheet.lots) == if openUnit ∧ rank*d < 600*num then 1 else 0)
        if valid != decide (0 < num ∧ num ≤ d ∧ (600*num)%d = 0) then throwError "доля {lo} {num}/{d}"
        count := count + 1
  Lean.logInfo m!"Проверено {count} историй повторного дробления"
LEAN
