#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Audit.BookTraceLoanSingleton
open Obligations.Audit.BookFill.Intake.OriginTrace
open Capital Capital.Example

def singleLoan (c : Capital.Contract) (v : View) :=
  Capital.check forms1 (fun _ => false) (fun _ : Unit => ()) (fun _ => c)
    .full v (fun _ => true) [()] [()]

def varied (cash : Nat) : Obligations.Audit.BookFill.Intake.Packet String Nat := {sampleP with cash := cash}
def pairForms (cash : Nat) (i : Bool) :=
  if i then Obligations.Audit.BookFill.Intake.Desk.input
    (Obligations.Audit.BookFill.Intake.strip (varied cash)) 0 else forms1 ()
def beforePayment := termsAt day10 3 1400 1600
def jointLoan (cash : Nat) (mode : Mode) :=
  Capital.check (pairForms cash) (fun _ => false) id (fun _ => beforePayment)
    mode .byTermAndPayment (fun _ => true) [false,true] [false,true]

run_cmd do
  let mut count := 0
  for lastDay in [day5,day6,day10] do
    for d in [3,5,6,7,8] do
      for a in [0,1000,1100,1200,1300,1399,1400,1500,1900] do
        let c := termsAt lastDay d a (a+200)
        let n := if d ≤ lastDay.serial then a+200 - max a 1400 else 0
        let known := if d < 7 then n else 0
        let gap := if d == 7 then n else 0
        unless observation c == some (known,gap,[300,100,1000],[lastDay.serial]) do
          throwError "Расчёт расходится с журналом {lastDay.serial} {d} {a}"
        unless singleLoan c .byTermAndPayment do
          throwError "Расхождение после уточнения {lastDay.serial} {d} {a}"
        count := count + 1
  if singleLoan (dueClaim day5) .original then throwError "Утрачен конфликт срока"
  unless singleLoan (dueClaim day5) .byTerm do throwError "Не учтён срок"
  if singleLoan priorClaim .byTerm then throwError "Утрачен конфликт погашенной части"
  if singleLoan (termsAt day10 6 1950 2200) .byTermAndPayment then throwError "Выход за размер взноса"
  if singleLoan (termsAt day10 6 500 499) .byTermAndPayment then throwError "Обратная разметка"
  let c := dueClaim day10
  let bad := {c with schedule := [⟨1,2101,.fixed day1⟩]}
  if singleLoan bad .byTermAndPayment then throwError "Подмена суммы договора"
  for x in [300,301,325,350,375,399,400,401,450,499,500,501] do
    let r := Capital.extract (pairForms x true) beforePayment
    match r with
    | .error _ => throwError "Ошибка журнала {x}"
    | .ok row =>
      unless row.result.confirmed == 500 - x && row.result.undecided == 0 do
        throwError "Не учтён платёж {x}"
    unless jointLoan x .dated == (x == 300 || x == 501) do
      throwError "Неожиданный результат без журнала {x}"
    unless jointLoan x .full do throwError "Не удалось согласовать журнал {x}"
  Lean.logInfo m!"Проверено 12 пар дел с разными поступлениями или контрольным совпадением"
  Lean.logInfo m!"Проверено {count} сценариев, два конфликта и три ошибки документов"
LEAN
