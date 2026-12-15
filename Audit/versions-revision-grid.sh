#!/usr/bin/env bash
# Запуск из рабочей модели после сборки Audit.BookVersionsLawTest.
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Audit.BookVersionsLawTest
open Obligations.Audit.BookFill.Versions.Tests
def sweep (ns : List Nat) :=
  let tests := ns.bind fun n => (List.range 31).bind fun a => (List.range 31).map fun b =>
    let ok := tryRevision false n (Int.ofNat a) (Int.ofNat b)
    (ok,ok != (a == b))
  (tests.length,(tests.filter Prod.fst).length,(tests.filter Prod.snd).length)

run_cmd do
  let (total, passed, errors) := sweep ((List.range 28).map (fun n => n+12))
  Lean.logInfo m!"Предварительный ответ. Проверено {total}, совместимы {passed}, расхождений {errors}"
  unless total == 26908 && passed == 868 && errors == 0 do
    throwError "Результат не совпал с доказанным критерием"
LEAN
