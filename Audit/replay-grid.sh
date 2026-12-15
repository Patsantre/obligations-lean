#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Audit.BookTraceLoanReplayGap
open Obligations.Audit.BookFill.Intake
open OriginTrace Capital Capital.Example

def individual (js : List Bool) :=
  Normal.screen Activity.forms (fun _ => false) id (fun _ => Activity.bundle)
    .full .byTermAndPayment (fun _ => true) [false,true] js

def calendars (v : View) := Replay.catalogue Activity.forms (fun _ => false) id
    (fun _ => Activity.bundle) v (fun _ => true) [false,true] [false,true]

def schedules (v : View) :=
  Replay.catalogue Two.twoForms (fun _ => false) (fun _ : Bool => ())
    (fun i => if i then Two.alternate else Two.both) v (fun _ => true) [()] [false,true]

def gap (lastDay : Obligations.Surety.Deadline.Date) :=
  Replay.checkAll forms1 (fun _ => false) id
    (fun _ => {reminder with duration := .fixed lastDay}) .byTermAndPayment (fun _ => true) [()] [()]

run_cmd do
  unless individual [] && individual [true] && individual [false] && !individual [false,true] do
    throwError "Не воспроизведён конфликт календарей"
  for v in [View.original,.byTerm,.byTermAndPayment] do
    unless calendars v do throwError "Календарные данные не различены"
    unless schedules v == decide (v = .byTermAndPayment) do
      throwError "Утрачен конфликт внутри расчёта"
  unless !gap day6 && gap day10 do throwError "Не различены сроки претензии"
  let mut count := 0
  for n in [3,4,5,6,7,9,10] do
    for c in Normal.family (fun _ : Unit => Activity.bundle) () do
      let plan := Normal.version (fun _ : Unit => Activity.bundle) c
      let f := Activity.form n
      match Capital.extract f plan, Replay.replay (Replay.capture plan f) with
      | .ok r, .ok p =>
        unless p == r.result do throwError "Утрачен результат {n}"
        count := count + 1
      | _,_ => throwError "Ошибка документов {n}"
  unless count == 56 do throwError "Неполная проверка"
  Lean.logInfo m!"Проверено {count} повторных расчётов, 3 формы, 2 варианта срока претензии"
LEAN
