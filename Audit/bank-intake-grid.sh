#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Audit.BookIntakeBankTests
open Obligations.Audit.BookFill.Intake Obligations.Audit.BookFill.Intake.Examples
open Obligations.Audit.BookReadings

-- В этом примере пределы равны 30, 420 и 0 при общем платеже 450.
def verifySplit (loss bank surety : Nat) :=
  let principal := loss - bank - surety
  let b := {original with loss := loss, established := some ⟨bank,principal,surety⟩}
  let expected := bank <= 30 && bank <= loss && loss <= bank + 420 && surety == 0
  b.read.isSome == expected

run_cmd do
  let mut count := 0
  for loss in List.range 453 do
    let b := {original with loss := loss}
    unless b.read.isSome == decide (loss ≤ 450) do throwError "Неверная граница убытка {loss}"
    for bank in List.range 33 do
      for surety in [0,1] do
        unless verifySplit loss bank surety do throwError "Ошибка распределения {loss}, {bank}, {surety}"
        count := count + 1
  Lean.logInfo m!"Проверено 453 случая без распределения и {count} с распределением"
  for lock in [false,true] do
    for n in [12,15,16,17,39] do
      for a in [-1,0,17,18,30,31] do
        for b in [-1,0,17,18,30,31] do
          let files := strip ∘ pair n a b
          let ok := reviewAll files (fun _ => lock) sarbash [false,true]
          unless ok == (verdict lock n a b).isNone do throwError "Ошибка сверки {lock}, {n}, {a}, {b}"
  Lean.logInfo "Проверено 360 пар дел, расхождений нет"
LEAN
