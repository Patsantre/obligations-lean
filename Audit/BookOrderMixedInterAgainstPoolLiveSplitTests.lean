import Lean.Elab.Command
import Audit.BookOrderMixedInterAgainstPoolLiveSplitJoint
import Audit.BookOrderMixedInterAgainstPoolLiveTests
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

namespace Interleave
open BatchTimeline (Ledger Notices write)
open BatchPayments (Answer)
namespace TimedReplay
namespace Against
namespace Pool
namespace Live
open Subsidiary (Portion)
namespace Split
namespace Scenarios
open Cases412 (day resale rub)
open Pool.Examples (paidAfter race first)
open ChargeTests BookSanctionTests
set_option maxHeartbeats 24000000

def sell (a b : String) (d : Nat) (scope : ClaimTransfer.Portion) : Entry String :=
  .sell {proposal := {resale with id := "продажа/" ++ toString d, move := {resale.move with fromParty := a,toParty := b,effective := day d}}, scope := {principal := scope}}
def pay (a : String) (d n : Nat) : Entry String :=
  .pay ("платёж/" ++ toString d) (day d) ⟨"Д",a,.money rub,n,false⟩

def target := (first 300).notice.passive.target
def timeOf (f : Batch String) := closing ⟨f,day 6⟩
def test (f : Batch String) (xs : List (Entry String)) (check : Record String → Bool) :=
  Samples.verify f [] fun z => (branch (timeOf f) target xs z).any check

def stable (f : Batch String) (xs : List (Entry String)) (a : String) :=
  robust ⟨f,day 6⟩ .sarbash2016 (fun z => view (timeOf f) target xs z a)
    (eventFile policy Cases.d true true).journal (receipts true) one (fun _ _ => true)
    (fun _ : Unit => constant true) [()] [()]

def chain (x n y : Nat) :=
  [sell "Н" "В" 8 (.amount x),pay "В" 9 n,sell "В" "Г" 10 (.amount y)]

run_cmd do
  let f := paidAfter 200 500
  let xs := chain 400 100 200 ++ [sell "Г" "Н" 11 (.fraction 1 2),sell "В" "Д" 12 .whole]
  unless test f xs (fun r => amount "Н" r.sheet == 300 && amount "В" r.sheet == 0 &&
      amount "Г" r.sheet == 100 && size (r.sheet.past.map Mark.part) == 600) do
    throwError "возврат доли и совпадение лиц"
  for bad in [[sell "Н" "В" 8 (.fraction 1 7)], [pay "В" 8 100],
      [sell "Н" "В" 8 .whole,pay "В" 8 10],
      [sell "Н" "В" 8 .whole,sell "Н" "Г" 9 .whole],
      [pay "Н" 8 10,.pay "платёж/8" (day 9) ⟨"Д","Н",.money rub,10,false⟩]] do
    if test f bad (fun _ => true) then throwError "принята недопустимая история"
  let sale := [sell "Н" "Г" 8 (.amount 500)]
  unless stable (race 300 300) sale "Г" == some true &&
      stable (race 300 300) sale "Н" == some false do throwError "изменчивость остатка"
def pending (cap : Nat) : Batch String :=
  let q := Pool.Examples.issue "Б" "поставка" "Н" 6 300
  let src := {Pool.Examples.original "Н" 1 "поставка" with scope := {principal := .amount 300}}
  let later := {q with notice.active.limitationExpired := .pending}
  ⟨Cases412.book 1,fun _ => src,[later,Pool.Examples.issue "А" "поставка" "Н" 3 cap]⟩

run_cmd do
  let f := pending 300
  if Pool.Examples.checkOrder f [] (fun _ => true) then throwError "ожидался пробел при отдельном чтении"
  unless Samples.verify f [] (fun z => Pool.Examples.amounts 300 0 (report z)) do
    throwError "после полного зачёта давность по следующему заявлению не меняет остаток"
  if Samples.verify (pending 299) [] (fun _ => true) then throwError "пропущен пробел при остатке единица"
  let wrong := {(first 300) with notice.passive.subject := .money "иная валюта"}
  if Samples.verify (Pool.Examples.list [wrong]) [] (fun _ => true) then throwError "неверный предмет"
  let src := Cases412.sequence "Н" 800 5
  let b : Batch String := ⟨src.other,fun _ => src,[⟨src.statement,src.basis,src.early⟩]⟩
  let order := Titles.Former.NoticeTests.legal [Cases412.previous,Cases412.next,Cases412.letter,Cases412.receipt]
  let result := fun mode n => (checkBook ⟨b,day 6⟩ mode
    (fun z => Pool.Examples.outcome "А" (report z) == some n)).run order
  unless result .sarbash2016 0 && result .plenum54 300 do throwError "смешаны трактовки"
end Scenarios
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
