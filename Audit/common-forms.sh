#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderFormCommonCache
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
  let mut nChecked := 0
  let mut nAccepted := 0
  let mut nDenied := 0
  for i in List.range 31 do
    let d := Int.ofNat i
    let archive := {db with amounts := [(bankId bankEntry,d)]}
    let first := request (some d)
    for value in none :: (List.range 31).map (fun n => some (Int.ofNat n)) do
      for n in [149,150] do
        let actual := checkPair archive first (request value) n standard
        let expected := if value.isNone || value == some d then some (n == 150) else none
        unless actual == expected do
          throwError "Архив {d}, запись {repr value}, зачёт {n}, получено {repr actual}"
        nChecked := nChecked + 1
        if actual == some true then nAccepted := nAccepted + 1
        if actual == some false then nDenied := nDenied + 1
  Lean.logInfo m!"Пар {nChecked}, приняты {nAccepted}, отвергнуты после загрузки {nDenied}, не загружены {nChecked-nAccepted-nDenied}"
  let req := request (some 17)
  let journal := db.journal
  let pay := journal.payments
  let sales := journal.sales
  for broken in [{db with banks := []},{db with courts := []},{db with amounts := []},
      {db with banks := db.banks ++ db.banks},{db with courts := db.courts ++ db.courts},
      {db with amounts := db.amounts ++ db.amounts},
      {db with journal := ⟨[],sales⟩},{db with journal := ⟨pay,[]⟩},
      {db with journal := ⟨pay ++ pay,sales⟩},{db with journal := ⟨pay,sales ++ sales⟩},
      eventFile policy ⟨17,by decide⟩ true false] do
    unless (checkPair broken req req 150 standard).isNone do throwError "Принят повреждённый архив"
  for (docs,expected) in [(standard,true),(alternate,true),(swapped,false),
      (previous :: standard.reverse,true),([lotBRecord,previous,subsequent],false)] do
    unless checkPair db req req 150 docs == some expected do throwError "Ошибка квитанций"
  Lean.logInfo "Проверены 11 изменений архива и 5 вариантов квитанций"
LEAN
