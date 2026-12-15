#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleDateTests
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
open TimedReplay.Titles.Former.NoticeTests (legal)
open Cases412 (day)
open Flow.Title.Dated
open Flow.Title.Dated.Tests (letter first second exampleFile payment key)
run_cmd do
  let mut good := 0
  for a in [0,12,13,14] do
    for b in [0,13,14] do
      for afterMail in [false,true] do
        for who in ["Д","А","Б","В"] do
          for n in [1,10,35,69,70,71,100,150] do
            let l := letter first a
            let m := letter second b
            let ns := (if a == 0 then [] else [l]) ++ (if b == 0 then [] else [m])
            let f := {exampleFile n who ns with sales := [second,first],orders := [⟨"возврат/2",who,some "II",.deduct 5⟩]}
            let letters := ns.map fun t => Dated.delivery t (day 13)
            let es := if afterMail then letters ++ [Dated.Tests.payment] else Dated.Tests.payment :: letters
            let res := Dated.solve f .sarbash2016 (legal es)
            if res.isSome != (n ≤ 70) then throwError "допуск {a} {b} {afterMail} {who} {n}"
            if let some u := res then
              let notified := if b == 13 && afterMail then "Б" else if a == 12 || (a == 13 && afterMail) then "А" else "Д"
              let amount := if who == "Б" || who == notified then n else 0
              let debt := if who == "Б" then 0 else amount-5
              unless postedAt u.journal key paid == amount && postedAt u.journal key mistaken == n-amount &&
                postedAt u.journal key onward == debt && left u.journal.stock (key,some "II") == 70-amount &&
                left u.journal.stock (key,some "I") == 80 && left u.journal.stock (key,none) == 50 &&
                due u.register.core.debts == 450-amount && openAmount u.register.core.book == 600 do
                throwError "остатки {a} {b} {afterMail} {who} {n}"
              good := good+1
  Lean.logInfo m!"Проверено 768, принято {good}, отклонено {768-good}"
LEAN
