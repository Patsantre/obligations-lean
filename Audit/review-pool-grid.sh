#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleDateReviewTests
open Obligations Obligations.Audit Obligations.Audit.BookFill
open Sales.Timed.OrderAudit.Timeline Sales.Timed.OrderAudit.Timeline.Mixed
open Proceedings Interleave TimedReplay.Against TimedReplay.Against.Pool
open TimedReplay.Against.Pool.Examples
set_option maxHeartbeats 1800000000
set_option maxRecDepth 8192
open Live.Split
open Live.Split.Round
open Live.Split.Round.Agenda
open Live.Split.Round.Agenda.Funds
open Flow.Title
open Flow.Title.Dated
open Flow.Title.Dated.Review.Tests (bill proof answer sourceId failure)
run_cmd do
  let mut good := 0
  let f := Dated.Tests.exampleFile 100 "Д" [Dated.Tests.atDay]
  for priorNotice in [false,true] do
    for turnover in [false,true] do
      for n in [0,1,30,50,80,100,101] do
        for a in [0,1,10,50,100] do
          for b in [1,10,20,30,50,100] do
            let kind := if turnover then Kind.turnover else Kind.refund
            let who := if turnover then "А" else "К"
            let x := bill a 14 kind who
            let y := bill b 15 kind who
            let es := if priorNotice then [Dated.Tests.arrival,Dated.Tests.payment]
              else [Dated.Tests.payment,Dated.Tests.arrival]
            let got := Review.Tests.check f (proof n) [y,x] es
            let dueNow := if priorNotice then n else 100
            let allowed := priorNotice != turnover && dueNow ≤ 100 && a > 0 && a+b ≤ dueNow
            if got.toOption.isSome != allowed then throwError "допуск {priorNotice} {turnover} {n} {a} {b}"
            if allowed then
              unless got.toOption.any (answer (if priorNotice then 0 else 100) (dueNow-a-b) (a+b) (100-dueNow)) do
                throwError "баланс {n} {a} {b}"
              good := good+1
            else
              let expected := if priorNotice && n > 100 then Review.Issue.cap sourceId else
                Review.Issue.remittance (if priorNotice == turnover || a == 0 || a > dueNow then x.2.id else y.2.id)
              unless failure got expected do throwError "диагноз {priorNotice} {turnover} {n} {a} {b}"
  Lean.logInfo m!"Проверено 840, принято {good}, отклонено {840-good}"
LEAN
