#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderFormCommonMergeRun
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

def checkPair (ar : Archive String) (a b : Common.Request String Nat) (n : Nat)
    (docs : List (Voucher String)) :=
  Common.check (receipts true) ar (both a b) flag [false,true] (by intro i; cases i <;> simp)
    (fun i => position (if i then n else 150)) (also ⟨5,3⟩) (fun _ => 1000) docs
run_cmd do
  let mut totalPairs := 0
  let mut agreePairs := 0
  let range := none :: (List.range 31).map (fun n => some (Int.ofNat n))
  for a in range do
    for b in range do
      let x := request a
      let y := request b
      let merged := Common.merge db (both x y) [false,true,false]
      let agree := a.isNone || b.isNone || a == b
      let expected := if agree then a <|> b else none
      unless Events.amountAt merged x.bank == expected do
        throwError "Неверная ведомость {repr a} {repr b}"
      let distinct := {y with bank := ("другой банк",y.bank.2)}
      let separate := Common.merge db (both x distinct) [true,false,true]
      unless Events.amountAt separate x.bank == a && Events.amountAt separate distinct.bank == b do
        throwError "Смешаны разные банковские ключи"
      totalPairs := totalPairs + 1
      if agree then agreePairs := agreePairs + 1
  Lean.logInfo m!"Пар сумм {totalPairs}, согласованы по общему ключу {agreePairs}, проверены также разные ключи"
  let x := request (some 17)
  for b in [none,some 17,some 18] do
    let y := request b
    let fresh := Common.merge {db with amounts := []} (both x y) [false,true]
    let expected := if b == some 18 then none else some true
    unless checkPair fresh x y 150 standard == expected do throwError "Ошибка совместного расчёта"
  Lean.logInfo "Проверены пропуск, совпадение и конфликт при построении ведомости с нуля"
LEAN
