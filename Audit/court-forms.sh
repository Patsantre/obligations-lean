#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderFormCommonUnionCalendarCourtPairs
open Obligations.Audit Obligations.Audit.BookFill
open Sales.Timed.OrderAudit Sales.Timed.OrderAudit.FromForm
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open ChargeTests BookSanctionTests Events

def request (t : BookSanctions.Terms String String) (delta : Option Int) : Common.Request String Nat :=
  let z := Intake.Examples.sample t none delta 1200 8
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
def fileAt (p : Payment String) (b : Bank String) : Common.Union.Calendar.File String :=
  ⟨[p],[b],db.journal.sales,db.amounts⟩

open Common.Union.Calendar.Court
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
open BookPaymentLiabilityTests BookPayments
def cert (t : BookSanctions.Terms String String) : Certified String :=
  fromPayments c h start b rs key "просрочка" d BookReadings.sarbash t
    ⟨constant _,Court.empty,constant _,Court.empty,constant _⟩ (constant _)

def testRuling (n : Nat) := {policy with record := some (doc n)}

def runPair (a b : BookSanctions.Terms String String) (duplicate : Bool := false) :=
  Court.check (receipts true)
    (fun i : Bool => if i then [cert b] else if duplicate then [cert a,cert a] else [cert a])
    (fun _ => fileAt pay0 bank0)
    (both (request a (some 17)) (request b (some 17))) flag [false,true] (by intro i; cases i <;> simp)
    (fun _ => position 150) (also ⟨5,3⟩) (fun _ => 1000) standard


def rateTable : Table (Option Obligations.CurrencyClause.Nominal) :=
  ⟨List.replicate 99 none,some ⟨0,1,by decide⟩,[]⟩

def regional : Regional := fun a b => if (a,b) = ("округ","рубль") then rateTable.atDay else fun _ => none
def regionalData : Regions regional := by
  refine ⟨[("округ","рубль")],?_,?_⟩
  · intro a b h
    exact if_neg (fun e => h (by simp [e]))
  · intro a b
    unfold regional
    exact if h : (a,b) = ("округ","рубль") then by rw [if_pos h]; exact rateTable.cycle
      else by rw [if_neg h]; exact constant none

def adjustment : Adjustment := fun _ _ _ n => .ok n
def pt : Point := (true,2,⟨99,0⟩,100)
def adjusted : Adjustment := fun a b c d => if (a,b,c,d) = pt then .ok 98 else .ok d
def changeData : Changes adjusted := by
  refine ⟨[pt],?_⟩
  intro p h
  exact if_neg (fun e => h (by simp [show p = pt from e]))

run_cmd do
  unless !sameRegions Court.empty regionalData && !sameRegions regionalData Court.empty do
    throwError "Пропущена нулевая ставка на 99-й день"
  let noChange : Changes adjustment := ⟨[],fun _ _ => rfl⟩
  unless !sameChanges noChange changeData && !sameChanges changeData noChange do
    throwError "Не замечено изменение базы"
  let terms := [pending,tiny] ++ (List.range 28).map (fun i => testRuling (i+12))
  let mut count := 0
  for a in terms do
    let db' := readFile [cert a] (fileAt pay0 bank0)
    unless (Common.fetch (receipts true) db' (request a (some 17)) flag).isSome do
      throwError "Не загружается собственная запись"
    for b in terms do
      let want := decide (a = b)
      let got := matchesCourt (cert a) (cert b)
      unless got == want do throwError "Пара {count}, ожидалось {repr want}, получено {repr got}"
      count := count + 1
  for a in [policy,pending,tiny,testRuling 12,testRuling 39] do
    for b in [policy,pending,tiny,testRuling 12,testRuling 39] do
      let want := if a = b then some true else none
      unless runPair a b == want do throwError "Ошибка объединения архивов"
  for t in [policy,pending,tiny,testRuling 12,testRuling 39] do
    let bad := conflicts (receipts true) (fun i : Bool => if i then [cert t] else [cert policy])
      (fun _ => fileAt pay0 bank0) (both (request policy (some 17)) (request t (some 17))) flag [false,true]
    let want := if policy = t then [] else [(false,true),(true,false)]
    unless bad == want do throwError "Неверные пары конфликтов {repr bad}"
    let foreign := disputed (cert policy) [cert policy,cert t]
    unless foreign.length == (if policy = t then 0 else 1) do throwError "Неверный список решений"
  unless runPair policy policy true == none do throwError "Скрыт повтор в исходном архиве"
  Lean.logInfo m!"Проверено пар судебных записей {count}, повтор, ставки и изменение базы"
LEAN
