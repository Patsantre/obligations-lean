#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderMixedInterAgainstPoolLiveTests
open Obligations Obligations.Audit Obligations.Audit.BookFill
open Sales.Timed.OrderAudit.Timeline Sales.Timed.OrderAudit.Timeline.Mixed
open Proceedings Interleave TimedReplay.Against TimedReplay.Against.Pool
open TimedReplay.Against.Pool.Examples
set_option maxHeartbeats 450000000
set_option maxRecDepth 8192
open Live.Samples
run_cmd do
  let mut count := 0
  for x in [0,1,100,299,300,499,500,700] do
    for n in [1,100,300,499,500,600,699,700,799,899,999,1000,1200] do
      for y in [0,1,99,100,200,300,499,500,800] do
        let firstUsed := min 500 x
        let cash := min n (1000-firstUsed)
        do
          let secondUsed := min y (min (500-firstUsed) (1000-n-firstUsed))
          unless verifyAmounts (between x n y) firstUsed cash secondUsed do
            throwError "остаток при перепродаже {x} {n} {y}"
          count := count + 1
  for x in [0,1,199,300,499,500,501] do
    for y in [0,1,201,300,500,700] do
      let i := min 500 x
      let j := min 500 y
      unless verify (race x y) [a,b] (fun z => amounts i (min y (500-i)) (Live.report z)) &&
          verify (race x y) [b,a] (fun z => amounts (min x (500-j)) j (Live.report z)) do
        throwError "конкуренция {x} {y}"
      count := count + 2
  for lo in [0,1,50,99,100,150,300,500,800,999] do
    for width in [1,49,100,250,300,500] do
      let hi := min 1000 (lo+width)
      let f := paidAfter lo hi
      let off := min (hi-lo) 300
      unless verify f [] (fun z => match Live.Samples.inspect f z with
        | none => false
        | some ⟨_,s⟩ =>
          let cash := (s.stock.spent.filter (·.reason == .cash)).map Live.Mark.part
          s.state.account.remaining == 900-off && Live.marked .offset s.stock == off &&
            (List.range 1000).all (fun u =>
              let expected := u < min lo 100 ∨ (lo+off ≤ u ∧ u < off+100)
              Live.hits u cash == (if expected then 1 else 0))) do
        throwError "погашение свободных участков {lo} {hi}"
      count := count + 1
  for share in [1,100,300,450,500,550,700,999] do
    for x in [1,100,300,500] do
      for n in [1,50,99,100,201,450,600] do
        let base := between x n 300
        let f := {base with register := fun k => {base.register k with scope := {principal := .amount share}}}
        let a₁ := min x share
        let paid := min n (share-a₁)
        let resale := share-a₁-paid
        let a₂ := min 300 (min resale (500-a₁))
        unless verify f [] (fun z => amounts a₁ a₂ (Live.report z) &&
            match Live.Samples.inspect f z with
            | none => false
            | some ⟨_,s⟩ =>
              s.state.account.retained == 1000-share && s.state.account.otherUnapplied == n-paid &&
              s.state.account.remaining == 1000-share+(resale-a₂) &&
              s.state.stages.map (·.quantity) == [share,resale]) do
          throwError "частичная уступка {share} {x} {n}"
        count := count + 1
  Lean.logInfo m!"Проверено {count} историй"
LEAN
