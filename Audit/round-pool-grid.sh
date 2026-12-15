#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundTests
open Obligations Obligations.Audit Obligations.Audit.BookFill
open Sales.Timed.OrderAudit.Timeline Sales.Timed.OrderAudit.Timeline.Mixed
open Proceedings Interleave TimedReplay.Against TimedReplay.Against.Pool
open TimedReplay.Against.Pool.Examples
set_option maxHeartbeats 950000000
set_option maxRecDepth 8192
open Live.Split
open Live.Split.Round
open Live.Split.Round.Cases (sold wire claim script letter postedTo)
run_cmd do
  let mut count := 0
  for lo in [0,150,300,600] do
    let f := Cases.completeFile (paidAfter lo (lo+300))
    for share in [1,100,150,299,350,500,600] do
      for cash in [1,50,149,300,599,700] do
        for notified in [false,true] do
          for first in [false,true] do
            let ns := if notified then [letter 8 "Н" "В" 9] else []
            let x := script [sold 8 "Н" "В" share,wire 10 "В" "К" cash,
              claim 11 (if first then "В" else "Н") 150,claim 12 (if first then "Н" else "В") 150] ns
            let credited := if notified then 0 else min share cash
            let left := share-credited
            let right := 600-share
            let v := min (min 150 left) (if first then 200 else 200-min 150 right)
            let n := min (min 150 right) (200-v)
            unless Cases.test f x (fun w => Cases.amounts w (right-n) (left-v) &&
              postedTo w "Н" == some n && postedTo w "В" == some v &&
              Cases.paid w == [(credited,min cash share-credited,cash-share)] &&
              Live.size (w.page.record.sheet.past.map Live.Mark.part) == 400+credited+n+v) do
              throwError "сверка {lo} {share} {cash} {notified} {first}"
            count := count + 1
  for share in [51,100,200,350,600] do
    for part in [1,49,80,150,249,400,600] do
      for cash in [1,50,99,150,250,450] do
        for second in [false,true] do
          let first := letter 8 "Н" "В" 9
          let ns := if second then [first,letter 9 "В" "Г" 10] else [first]
          let x := script [sold 8 "Н" "В" share,sold 9 "В" "Г" part,wire 11 "Г" "В" cash,
            claim 12 "Г" 150,claim 13 "В" 150] ns
          let bought := min share part
          let paid := if second then 0 else min bought cash
          let g := min 150 (bought-paid)
          let v := min (min 150 (share-bought)) (200-g)
          unless Cases.test Cases.base x (fun w => Cases.amounts w (600-share) (share-bought-v) &&
              amount "Г" w.page.record.sheet == bought-paid-g &&
              postedTo w "Г" == some g && postedTo w "В" == some v &&
              Cases.paid w == [(paid,min cash bought-paid,cash-bought)]) do
            throwError "приобретатели {share} {part} {cash} {second}"
          count := count + 1
  Lean.logInfo m!"Проверено {count} историй с новыми зачётами"
LEAN
