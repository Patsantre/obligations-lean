#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderMixedInterAgainstTests
open Obligations Obligations.Audit Obligations.Audit.BookFill
open Sales.Timed.OrderAudit.Timeline Sales.Timed.OrderAudit.Timeline.Mixed
open Proceedings Interleave TimedReplay Against Against.Cases412
open Titles.Former.NoticeTests (legal)
set_option maxHeartbeats 260000000
set_option maxRecDepth 8192

-- Для этих документов первое уведомление пришло в течение четвёртого
-- дня, второй переход уже завершён к платежу, заявление получено на шестой.
run_cmd do
  let mut count := 0
  let mut differences := 0
  for due in [1,4,5,6,7] do
    for party in ["К","Н","В"] do
      for payee in ["К","Н","В"] do
        for n in [1,300,699,700,701,800,1000,1200] do
          for known in [true,false] do
            let es := if known then [previous,Cases412.next,letter,receipt]
                      else [previous,Cases412.next,receipt,letter]
            let f := {Cases412.sequence payee n due with statement := statement due party}
            let prior := if payee == "В" || (payee == "Н" && !known) then 1000-n else 1000
            let main := if party == "В" && due ≤ 4 then min 300 prior else 0
            let later := if party == "В" && due ≤ 6 then min 300 prior else 0
            let expected := fun a b => totals "В" prior main (prior-main) a &&
              totals "В" prior later (prior-later) b
            unless (Against.compare f expected).run (legal es) do
              throwError "срок {due}, адресат {party}, получатель {payee}, сумма {n}, уведомление {known}"
            count := count + 1
            if main != later then differences := differences + 1
  unless count == 720 do throwError "Неполный перебор"
  Lean.logInfo m!"Проверено {count} дел по обеим трактовкам. Различий между трактовками {differences}"

-- На срезе заявления более поздние платежи не должны влиять на остаток.
run_cmd do
  let mut count := 0
  for n in [1,699,700,701,1000,1200] do
    let f := {Cases412.sequence "Н" n with statement := {statement 1 "В" with delivery := .received 5}}
    let s := Against.service f
    for (order,credited) in [([receipt,letter,s],true),([receipt,s,letter],true),
        ([letter,receipt,s],false),([letter,s,receipt],false),([s,receipt,letter],false),
        ([s,letter,receipt],false)] do
      let prior := if credited then 1000-n else 1000
      let used := min 300 prior
      let rule := Against.primary f (totals "В" prior used (prior-used))
      unless rule.run (legal ([previous,Cases412.next] ++ order)) do
        throwError "совпадающие отметки, сумма {n}, случай {count}"
      count := count + 1
  unless count == 36 do throwError "Пропущен порядок"
  Lean.logInfo m!"Проверено {count} порядков и сумм при одной временной отметке"
LEAN
