#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTests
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
open Live.Split.Round.Agenda.Funds.Checks (bill established)
open Cases412 (day)
open Live.Split.Round.Agenda.Funds.Flow.Examples (a b)
run_cmd do
  let mut acceptedCount := 0
  let sale := Flow.Examples.a
  let redirect := Flow.Examples.b
  let notice := extra (day 11) 33 5
  for share in [1,50,100,150,175,200,249,300,350,400] do
    for cash in [1,50,75,100,150,175,200,299,349] do
      for cap in [1,100,150,200,250] do
        let f := Flow.Examples.file [(3,.ordinary (Round.Cases.sold 11 "В" "Г" share)),
          (4,.send (bill .redirected "В" cash 0)),(5,.ordinary (Round.Cases.claim 11 "В" cap)),
          (6,.send (bill .refund "Д" (350-cash) 1)),(7,.ordinary (Round.Cases.claim 13 "Г" 180)),
          (8,.send (bill .excess "Д" 100 3))]
          {redirected := cash,refund := 350-cash,excess := 100}
        for order in [[sale,redirect,notice],[sale,notice,redirect],[notice,sale,redirect],
            [notice,redirect,sale],[redirect,notice,sale],[redirect,sale,notice]] do
          let mut left := 350
          let mut bought := 0
          let mut applied := 0
          let mut ok := true
          for e in order do
            if e == sale then
              bought := min left share
              if bought == 0 then ok := false
              left := left-bought
            if e == redirect then
              if cash > left then ok := false
              left := left-cash
            if e == notice then
              applied := min left (min cap 200)
              left := left-applied
          let second := min bought (min 180 (200-applied))
          let got := Flow.Examples.check f order (fun _ => true)
          if got != ok then throwError "допуск {share} {cash} {cap} {order.map Prod.snd} {ok}"
          if got then
            unless Flow.Examples.check f order (fun w =>
              volume w.sent == 450 && newCash w.sent == cash && due w.debts == 0 &&
              Round.Cases.amounts w.book 250 left && amount "Г" w.book.page.record.sheet == bought-second &&
              Round.Cases.postedTo w.book "В" == some applied && Round.Cases.postedTo w.book "Г" == some second &&
              openAmount w.book == 600-cash-applied-second) do throwError "остатки {share} {cash} {cap}"
            acceptedCount := acceptedCount+1
  Lean.logInfo m!"Проверено 2700 порядков, принято {acceptedCount}, отклонено {2700-acceptedCount}"
LEAN
