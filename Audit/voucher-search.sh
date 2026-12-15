#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderVoucherAmbiguity
open Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Timeline.Slices.Vouchers Distribution

-- Ternary digits assign each unit to neither receipt, the first, or the second.
def assignment (n code : Nat) (tag : Nat) :=
  (List.range n).filter fun u => (code / 3^u) % 3 == tag

def actual (n : Nat) (v : Voucher String) :=
  (List.range n).filter fun u => Timeline.Slices.touched v.spans u

run_cmd do
  let mut cases := 0
  let mut found := 0
  for n in List.range 6 do
    let face := fun _ : DebtId => n
    for i in List.range (n+2) do
      for j in List.range (n+2) do
        for limit in [false,true] do
          let a := {previous.ref with gross := i,credit := i,scope := if limit then some ⟨1,n⟩ else none}
          let b := {subsequent.ref with gross := j,credit := j,scope := none}
          let rs := [a,b]
          let sols := solutions face rs (fun xs => some (inspect face xs))
          let got := sols.map fun xs => xs.map (actual n)
          let mut want := []
          for code in List.range (3^n) do
            let x := assignment n code 1
            let y := assignment n code 2
            if x.length == i && y.length == j && !(limit && x.contains 0) then
              want := [x,y] :: want
          unless got.length == want.length && want.all (fun w => got.contains w) do
            throwError "Расхождение распределений {n} {i} {j} {limit}"
          let values := amounts sols a.key.1 ⟨5,2⟩ ⟨0,2⟩
          let expected := want.map fun w => ((w.headD []).filter (· < 2)).length
          unless values.all expected.contains && expected.all values.contains do
            throwError "Расхождение сумм {n} {i} {j} {limit}"
          cases := cases + 1
          found := found + got.length
  Lean.logInfo m!"Проверено наборов {cases}, допустимых распределений {found}"
  let a := {previous.ref with gross := 1,credit := 1,scope := none}
  let face := fun _ : DebtId => 4
  let check := fun xs => some (inspect face xs)
  unless (solutions face [a,a] check).length == 4 &&
      (solutions face [a,{a with gross := 2}] check).isEmpty &&
      (solutions face [] check).length == 1 &&
      (solutions face [a] (fun _ => none)).isEmpty do
    throwError "Ошибка на копии, конфликте реквизитов, пустом списке или отказе разбора"
LEAN
