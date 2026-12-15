#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderMixedInterHolderFormerCases
open Obligations Obligations.Audit Obligations.Audit.BookFill
open Sales.Timed.OrderAudit.Timeline Sales.Timed.OrderAudit.Timeline.Mixed
open Proceedings Interleave TimedReplay.Titles.Former NoticeTests ExamplesPay
set_option maxHeartbeats 260000000
set_option maxRecDepth 8192

-- Positions of the transfer, delivery, receipt and setoff in a permutation.
run_cmd do
  let mut count := 0
  let mut valid := 0
  let mut rejected := 0
  for i in [0:4] do
    for j in [0:4] do
      for k in [0:4] do
        for l in [0:4] do
          if i == j || i == k || i == l || j == k || j == l || k == l then continue
          for n in [1,300,699,700,701,1000,1200] do
            let p := ticket 10 n
            let order := [0,1,2,3].map fun x =>
              if x == i then effect else if x == j then arrive else if x == k then point p else decl
            for future in [true,false] do
              let d := withMail {mail with clearFutureDate := future}
              let live := i < k && i < l
              let mistake := j < k && (future || i < j)
              let wrong := if mistake then n else 0
              let paid := if mistake then 0 else n
              let credit := if l < k then 300 else min 300 (1000-paid)
              let rest := 1000-paid-credit
              let result := trial d [p] order (if live then outcome wrong credit rest else fun _ => true)
              unless result == live do
                throwError "позиции {i} {j} {k} {l}, платёж {n}, будущая дата {future}"
              if live then valid := valid+1
              if live && mistake then rejected := rejected+1
              count := count+1
  unless count == 336 && valid == 112 do throwError "Неполный перебор"
  Lean.logInfo m!"Проверено {count}, допустимых уступок {valid}, из них ошибочных платежей {rejected}"
LEAN
