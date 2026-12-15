#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Audit.BookTraceLoanAllocation
import Audit.BookBandsMixedCase
open Obligations.Audit.BookFill.Intake
open OriginTrace Capital Capital.Example Capital.Normal

open Capital.Example.Two

def assess (fs : Unit → Desk.Form String Nat) (c : Contract) (m : Mode) (v : View) :=
  Normal.audit fs (fun _ => false) (fun _ : Unit => ()) (fun _ => c) m v (fun _ => true) [()] [()]

def together (m : Mode) (v : View) :=
  Normal.audit twoForms (fun _ => false) (fun _ : Bool => ()) (fun b => if b then alternate else both)
    m v (fun _ => true) [()] [false,true]

run_cmd do
  for (c,n,g) in [(both,450,50),(alternate,350,150)] do
    match Capital.extract (twoForms ()) c with
    | .error _ => throwError "Документы не прошли"
    | .ok r =>
      unless r.result.confirmed == n && r.result.undecided == g do
        throwError "Неверно распределён последний платёж"
  let mut passes := 0
  let mut fails := 0
  for m in [Mode.short,.dated,.full] do
    for v in [View.original,.byTerm,.byTermAndPayment] do
      unless assess twoForms both m v do throwError "Конфликт в первом графике"
      let actual := together m v
      unless actual == (decide (m ≠ .short) && decide (v = .byTermAndPayment)) do
        throwError "Изменился результат совместной проверки"
      if actual then passes := passes + 1 else fails := fails + 1
  Lean.logInfo m!"Два варианта распределения, 32 истории, согласованы {passes} сочетания, конфликтов {fails}"
LEAN
