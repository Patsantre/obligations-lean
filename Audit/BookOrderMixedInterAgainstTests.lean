import Lean.Elab.Command
import Audit.BookOrderMixedInterAgainstCases
import Audit.BookOrderMixedInterAgainstCross
import Audit.BookOrderMixedInterAgainstAll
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
namespace Cases412
open ChargeTests BookSanctionTests ExamplesPay
open Titles.Former.NoticeTests (legal)
set_option maxHeartbeats 8000000
open BatchSettlementTests (start)
def request : OriginSale.Request String :=
  ⟨Titles.Former.NoticeTests.sale,rub,day 0,day 7,1,[big],start,(sample 1 []).basis,statement 1 "Н"⟩
def joint (f : File String) (mode : AssignedSetoff.Reading) (x y : Event) (test : Output String → Bool) :=
  certain f mode test (eventFile policy Cases.d true true).journal (receipts true) one
    (fun _ _ => true) (fun _ : Unit => prior x y) [()] [()]
def single (f : File String) (es : List Event) (test : Output String → Bool) :=
  (primary f test).run (legal es)

def stableView {V : Type} [DecidableEq V] (f : File String) (view : Output String → Option V) :=
  Against.robust f .sarbash2016 view (eventFile policy Cases.d true true).journal
    (receipts true) one (fun _ _ => true) (fun _ : Unit => prior previous next) [()] [()]

run_cmd do
  let early := [previous,next,letter,receipt]
  let late := [previous,next,receipt,letter]
  let standard := sequence "Н" 800
  let v := totals "В" 1000 300 700
  let u := totals "В" 200 200 0
  unless single standard early v && single standard late u do throwError "промежуточный кредитор"
  unless joint standard .sarbash2016 letter receipt v && joint standard .sarbash2016 receipt letter u do
    throwError "общая проверка"
  unless stableView standard (fun z => some z.holder) == some true &&
      stableView standard (fun z => some z.applied) == some false &&
      stableView standard (fun z => if z.applied == 200 then none else some z.holder) == some false do
    throwError "неопределённость потеряна"
  let split := sequence "Н" 800 5
  let zero := totals "В" 1000 0 1000
  unless (Against.compare split (fun a b => zero a && v b)).run (legal early) &&
      joint split .sarbash2016 letter receipt zero && joint split .plenum54 letter receipt v do
    throwError "трактовки смешаны"
  unless single (sequence "В" 800) early u && single (sequence "К" 800) late v do
    throwError "получатель платежа"
  unless single {standard with statement := statement 1 "Н"} early zero do throwError "адресат заявления"
  unless single {standard with basis := {standard.basis with established := false}} early zero do
    throwError "нет основания"
  let barred := {standard.statement.active with limitationExpired := .decided true (day 1)}
  unless single {standard with statement := {standard.statement with active := barred}} early zero do
    throwError "давность"
  let any := fun _ : Output String => true
  for f in [{standard with terms := {edition := .sinceJune2018}},
      {standard with more := [(78,⟨resale,none⟩)]},
      {standard with complete := day 5},
      {standard with statement := {standard.statement with delivery := .undelivered}},
      {standard with more := [(79,⟨{resale with move := {resale.move with fromParty := "К"}},none⟩)]}] do
    if single f early any then throwError "приняты конфликтующие или неполные данные"
  let arrive := Titles.Former.NoticeTests.arrive
  let paid := point big
  let a := legal [earliest,arrive,paid]
  let b := legal [earliest,paid,arrive]
  let one := OriginSale.reconcile request ⟨1000,0⟩ (totals "Н" 1000 300 700)
  let two := OriginSale.reconcile request ⟨200,0⟩ (totals "Н" 200 200 0)
  unless one.run a && two.run b && !one.run b && !two.run a do throwError "неверный остаток"
end Cases412
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
