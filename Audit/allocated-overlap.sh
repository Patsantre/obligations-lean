#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Audit.BookTraceLoanAllocatedGrid
open Obligations.Audit.BookFill.Intake
open OriginTrace Capital Capital.Example
def sets (b : Bool) :=
  let c := dueClaim day10
  let a := if b then 1600 else 1500
  {c with actions := c.actions ++ (termsAt day10 6 a (a+200)).actions}
def see (i : Bool) := (Allocated.read (forms1 ()) (sets i) .afterLast).map fun x =>
  (minimum x.query,maximum x.query,x.result.confirmed,x.result.undecided)

run_cmd do
  unless see true == some (200,400,400,0) && see false == some (200,400,300,0) do
    throwError "Нарушена контрольная пара"
  if Allocated.verify forms1 (fun _ => false) (fun _ : Bool => ()) sets .afterLast
      (fun _ => true) [()] [true,false] then throwError "Утрачен конфликт пересечений"
  unless Allocated.check forms1 (fun _ => false) (fun _ : Bool => ()) sets .afterLast
      (fun _ => true) [()] [true,false] do throwError "Не различены исходные участки"
  Lean.logInfo "Подтверждён конфликт 300 и 400 при общем диапазоне от 200 до 400"
LEAN
