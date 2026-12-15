#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderRivalTests
open Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Obligations.Audit.BookFill.ChargeTests
open Obligations.Audit.BookSanctionTests
open Timeline.Rival

def acceptedReport (v : Obligations.Audit.BookFill.Review String) (n : Nat) :=
  match assess base v with
  | .ok (some r) => decide (r = report n)
  | _ => false

def missingEvidence (v : Obligations.Audit.BookFill.Review String) :=
  match assess base v with
  | .error .debtorEvidence => true
  | _ => false

run_cmd do
  let j := (eventFile policy ⟨0,by decide⟩ true true).journal
  let mut count := 0
  for n in List.range 151 do
    let v := proofAt n
    let out := report n
    unless acceptedReport v n && acceptedReport {v with findings := [ruling n,ruling n]} n do
      throwError "Расхождение при зачёте {n}"
    let got := auditPath j (receipts true) one [()] (fun _ => enteredIV)
      (fun _ => v) (fun _ => out) (fun _ => continued)
    unless got == some (decide (n = 150)) do throwError "Несовместимый остаток при {n}"
    if got == some true then count := count + 1
    unless !checkRow j (receipts true) raw enteredIV v {out with received := 150} do
      throwError "Деньги ошибочно записаны первому приобретателю при {n}"
  let x := proofAt 0
  unless missingEvidence {x with findings := []} &&
      missingEvidence {x with findings := [ruling 0,ruling 150]} &&
      missingEvidence (proofAt 151) do throwError "Ошибка проверки доказательств"
  match assess {base with facts := tiedIV} x with
  | .error .sameMoment => pure ()
  | _ => throwError "При совпадении времени выбран победитель"
  Lean.logInfo m!"Проверена 151 сумма, с продолжением совместимы {count}. Проверены копии, ошибочная выручка, три ошибки доказательств и совпадение времени."
LEAN
