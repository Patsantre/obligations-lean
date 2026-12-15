#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderFormCommonUnionAnswers
open Obligations.Audit Obligations.Audit.BookFill
open Sales.Timed.OrderAudit Sales.Timed.OrderAudit.FromForm
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open ChargeTests BookSanctionTests Events

def request (delta : Option Int) : Common.Request String Nat :=
  let z := Intake.Examples.sample policy none delta 1200 8
  ⟨debtOf z.p,z.p.suretyPayment.day,courtId z.q,bankId (Events.raw z.bank),
    z.bank.candidate,z.bank.award,z.terms,z.other,z.contract,z.cut,z.day,z.wish,z.comparison,
    z.actor,z.facts,z.closed,z.hearing,z.cash,z.onDay,z.transfer,z.deal,z.difference,
    z.price,z.side,z.damage,z.path,z.attempt,z.second,z.group,z.job,z.exchange,
    (Intake.Desk.input (Intake.strip z) 0).till,z.fin⟩

def db := eventFile policy ⟨17,by decide⟩ true true

def position (n : Nat) : Common.Position String :=
  ⟨Rival.proofAt n,Rival.report n,"доля 600",200⟩

def both (a b : Common.Request String Nat) (i : Bool) := if i then b else a

open Common.Union

def fragment (delta : Int) : Fragment String :=
  ⟨[draft true true],[(bankId bankEntry,delta)]⟩

def fragments (a b : Fragment String) (i : Bool) := if i then b else a

def trial (left right : Fragment String) (a b : Option Int) (docs : List (Voucher String)) :=
  Common.Union.check (receipts true) db (fragments left right) (both (request a) (request b))
    flag [false,true] (by intro i; cases i <;> simp)
    (fun _ => position 150) (also ⟨5,3⟩) (fun _ => 1000) docs

def possibilities (left right : Fragment String) (a b : Option Int) :=
  Common.Union.answers (receipts true) db (fragments left right) (both (request a) (request b))
    flag [false,true] (by intro i; cases i <;> simp)
    (fun _ => position 150) (also ⟨5,3⟩) (fun _ => 0) [previous.ref]
    previous.ref.key.1 ⟨5,2⟩ ⟨200,300⟩

run_cmd do
  let good := draft true true
  let bad := draft true false
  let mut checks := 0
  for i in List.range 11 do
    for j in List.range 11 do
      for changed in [false,true] do
        for reverse in [false,true] do
          let first := {good with reported := i}
          let second := {good with reported := j,split := if changed then bad.split else good.split}
          let data := if reverse then [second,first,first] else [first,first,second]
          let reports := sales data
          let journal : Journal String String := ⟨[],reports⟩
          let left := good.paymentDay ≤ good.sold.day && good.sold.day ≤ i && i ≤ 8
          let right := good.paymentDay ≤ good.sold.day && good.sold.day ≤ j && j ≤ 8
          let want := if left && right && i == j && changed then none
            else if left && (!right || j ≤ i) then some first
            else if right then some second else none
          let actual := Events.saleAt journal good.debt endDate 8
          match actual,want with
          | none,none => pure ()
          | some x,some y => unless sameSale x y do throwError "Неверная сводка {i} {j}"
          | _,_ => throwError "Ошибка выбора {i} {j} {changed} {reverse}"
          checks := checks + 1
  Lean.logInfo m!"Проверено наборов сводок {checks}"
  let x := fragment 17
  let y := fragment 18
  let a := some 17
  let b := some 18
  let empty := {x with differences := []}
  let history := {x with reports := [good,{bad with reported := 7},{bad with reported := 9}]}
  for (left,right,v,w,docs,expected) in [
      (x,x,a,a,standard,some true),(x,x,a,a,alternate,some true),
      (x,x,a,a,swapped,some false),(x,y,a,b,standard,none),
      (x,y,a,none,standard,none),(y,x,none,a,standard,none),
      (x,empty,a,none,standard,some true),(x,empty,a,a,standard,none),
      (x,history,a,a,standard,some true), (x,{x with reports := [good,good]},a,a,standard,none),
      (x,{x with reports := [good,bad]},a,a,standard,none)] do
    let got := trial left right v w docs
    unless got == expected do throwError "Ожидалось {repr expected}, получено {repr got}"
  Lean.logInfo "Проверено 11 пар архивов с квитанциями"
  unless (Common.fetch (receipts true) (install db x) (request a) flag).isSome &&
      (Common.fetch (receipts true) (install db y) (request none) flag).isSome do
    throwError "Обе заявки должны проходить в собственных архивах"
  unless possibilities x x a a == some [] && (possibilities x y a none).isNone do
    throwError "Не различены отсутствие разметки и конфликт архивов"
  Lean.logInfo "Проверены независимая загрузка и два разных основания отказа"
LEAN
