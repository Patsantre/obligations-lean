#!/usr/bin/env bash
# Запуск из рабочей модели после сборки Audit.BookVersionsCatalogTests.
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Audit.BookVersionsCatalogTests
open Obligations.Audit.BookFill.Versions
open Tests

def expected (fixed : Bool) (n a b : Nat) : Option (Catalog.Conflict Bool) :=
  if fixed && n != 16 then some (false,true,.award (some n) (some 16))
  else if a != b then some (false,true,.bank a b)
  else none

def tally (fixed : Bool) :=
  let tests := (List.range 28).bind fun k => (List.range 31).bind fun a => (List.range 31).map fun b =>
    let hit := inspectPair fixed (k+12) (Int.ofNat a) (Int.ofNat b)
    let bad := hit != expected fixed (k+12) a b || hit.isNone != tryRevision fixed (k+12) (Int.ofNat a) (Int.ofNat b)
    (hit,bad)
  (tests.length,(tests.filter (fun t => t.1.isNone)).length,
    (tests.filter (fun t => match t.1 with | some (_,_,.award ..) => true | _ => false)).length,
    (tests.filter (fun t => match t.1 with | some (_,_,.bank ..) => true | _ => false)).length,
    (tests.filter Prod.snd).length)

run_cmd do
  for fixed in [true,false] do
    let (n,pass,court,bank,bad) := tally fixed
    Lean.logInfo m!"Закрепление {fixed}. Проверено {n}, совместимы {pass}, судебных конфликтов {court}, банковских {bank}, расхождений {bad}"
    unless n == 26908 && bad == 0 && pass == (if fixed then 31 else 868) &&
      court == (if fixed then 25947 else 0) && bank == (if fixed then 930 else 26040) do
      throwError "Неверная диагностика конфликтов"
LEAN
