#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Audit.BookTraceBalance
open Obligations.Audit.BookFill.Intake Obligations.Audit.BookFill.Intake.OriginTrace
open Obligations.Audit.BookReadings

run_cmd do
  let values := [0,1,99,100,101,1000000,18446744073709551616]
  let mut count := 0
  for n in [0,15,16,17,1000000] do
    for a in values do
      for b in values do
        let fs := filesWithBalances n a b
        let held := fun _ : Bool => false
        let ids := [false,true]
        unless Desk.compact fs held sarbash ids do
          throwError "Независимые остатки отклонены {n} {a} {b}"
        unless testCash fs held ids sameBalance == (a == b) do
          throwError "Ошибка связи остатков {n} {a} {b}"
        unless testCash fs held ids (fun v =>
            v false .untouched == a && v true .untouched == b &&
            v false .credit == v true .credit && v false .excess == v true .excess &&
            v false .repeated == v true .repeated && v false .closing == v true .closing) do
          throwError "Изменились суммы платежа {n} {a} {b}"
        count := count + 1
  if testCash bankExample (fun _ => false) [false,true] (fun _ => true) then
    throwError "Пропущен банковский конфликт"
  Lean.logInfo m!"Проверено {count} пар по пяти полям. Банковский конфликт сохранён"
LEAN
