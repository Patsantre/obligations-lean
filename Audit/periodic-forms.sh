#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderFormCommonUnionCalendarBoundary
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

open Common.Union.Calendar

def bank0 : Bank String := ⟨bankEntry,constant _,constant _⟩
def pay0 : Payment String := ⟨limited,constant _⟩
def payLater : Payment String :=
  ⟨{limited with opening := {limited.opening with terms :=
    {limited.opening.terms with activeOn := late 99}}},lateCycle 99⟩

def sameDay : Obligations.InterestForUse.Day := bankEntry.rates.calendar 0
def otherDay := {sameDay with keyBps := some 3651}

def bank1 := fromTables bankEntry ⟨[sameDay],sameDay,[sameDay,sameDay]⟩ ⟨[],.liable,[.liable]⟩
def bank2 := fromTables bankEntry ⟨List.replicate 99 sameDay,otherDay,[]⟩ ⟨[],.liable,[]⟩
def bank3 := fromTables bankEntry ⟨[],sameDay,[]⟩ ⟨List.replicate 99 .liable,.unknown,[]⟩

def fileAt (p : Payment String) (b : Bank String) : Common.Union.Calendar.File String :=
  ⟨[p],[b],db.journal.sales,db.amounts⟩

def comparePair (p : Payment String) (b : Bank String) (docs : List (Voucher String)) :=
  Common.Union.Calendar.check (receipts true) db.courts
    (fun i : Bool => if i then fileAt p b else fileAt pay0 bank0)
    (fun _ => request (some 17)) flag [false,true] (by intro i; cases i <;> simp)
    (fun _ => position 150) (also ⟨5,3⟩) (fun _ => 1000) docs

def samples : List (Table Bool) :=
  (List.range 5).bind fun n => (List.range 4).bind fun p =>
    (List.range 4).map fun v =>
      ⟨List.replicate n (v < 2),v % 2 == 1,List.replicate p (v ≥ 2)⟩

run_cmd do
  let mut count := 0
  for x in samples do
    for y in samples do
      let length := max x.initial.length y.initial.length +
        (x.rest.length+1)*(y.rest.length+1)
      let expected := (List.range length).find? fun i => x.atDay i != y.atDay i
      unless compareDays x.cycle y.cycle == expected do throwError "Ошибка сравнения периодов"
      count := count + 1
  Lean.logInfo m!"Проверено пар календарей {count}"
  unless compareDays bank0.rates bank2.rates == some 99 &&
      compareDays bank0.liability bank3.liability == some 99 &&
      compareDays pay0.active payLater.active == some 99 do throwError "Ошибка первого расхождения"
  for (p,b,docs,want) in [(pay0,bank0,standard,some true),(pay0,bank1,alternate,some true),
      (pay0,bank1,swapped,some false),(pay0,bank2,standard,none),
      (pay0,bank3,standard,none),(payLater,bank0,standard,none)] do
    let own := rawFile db.courts (fileAt p b)
    unless (Common.fetch (receipts true) own (request (some 17)) flag).isSome do
      throwError "Ошибка загрузки отдельного архива"
    let got := comparePair p b docs
    unless got == want do throwError "Ожидалось {repr want}, получено {repr got}"
  Lean.logInfo "Проверены шесть пар архивов и три расхождения на дне 99"
LEAN
