import Lean.Elab.Command
import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleAudit
import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowSourcesTests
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
namespace Round
namespace Agenda
namespace Funds
namespace Flow
namespace Title
namespace Tests
open Flow.Examples (file half)
open Funds.Checks (bill)
open Titles.Former.NoticeTests (legal)
open ChargeTests BookSanctionTests
set_option maxHeartbeats 32000000

def key := paymentKey (bill .refund "Д" 1 0)

def deed (id p q : String) (n : Nat) : Deed String := ⟨id,key,p,q,n⟩

def book (a b c : Nat) :=
  Flow.Examples.file [(3,.ordinary half),(4,.send (bill .refund "Д" a 1)),
    (5,.send (bill .refund "Д" b 2)),(6,.send (bill .refund "Д" c 3))]
    {redirected := 150,refund := 200,excess := 100}

def first := deed "I" "Д" "А" 150
def second := deed "II" "А" "Б" 70
def third := deed "III" "Б" "А" 30

def plan : List (Instruction String) :=
  [.next,.next,.assign first,.next,.assign second,.assign third,
    .route "возврат/1" "А",.route "возврат/2" "Б",.next]

def check (f : Flow.File String) (ds : List (Instruction String)) (test : Register String → Bool) :=
  (inspectBook f .sarbash2016 ds test).run (legal [])

def complete (w : Register String) :=
  (w.actual.map Funds.Transfer.recipient == ["Д","Б","А"]) && volume w.actual == 200 &&
    newCash w.actual == 0 && openAmount w.core.book == 600 && total (w.rights key) == 0 &&
    due w.core.debts == 250

run_cmd do
  let f := book 110 40 50
  unless check f plan complete do throwError "повторная уступка и частичный возврат"
  unless verify (eventFile policy Cases.d true true).journal (receipts true) OrderAudit.one
      (fun _ _ => true) (fun _ : Unit => constant true) [()] [()]
      (inspectBook f .sarbash2016 plan complete) do throwError "совместная проверка"
  let any := fun _ : Register String => true
  if check (book 111 39 50) plan any || check (book 110 41 49) plan any then
    throwError "подмена доли при той же общей сумме"
  let short := book 50 40 10
  unless check short plan (fun w => balance "А" (w.rights key) == 60 &&
      balance "Д" (w.rights key) == 40 && balance "Б" (w.rights key) == 0) do
    throwError "частичное погашение"
  unless check f [] (fun w => w.actual.all (fun x => x.recipient == "Д")) do
    throwError "уступка основного долга изменила возврат"
  for bad in [[.assign first], [.next,.assign first], [.next,.next,.assign first,.assign first],
      [.next,.next,.assign first], [.next,.next,.next,.route "возврат/1" "А"],
      [.next,.next,.next,.route "возврат/2" "Д"]] do
    if check f bad any then throwError "недопустимое распоряжение"
  if check (Flow.Examples.file [] {refund := 200}) [.next,.next,.assign first,
      .assign {second with id := first.id}] any then throwError "повтор номера уступки"
  for d in [{first with units := 0}, {first with units := 201}, {first with buyer := "К"},
      {first with buyer := "Д"}, {first with id := ""}, {first with seller := "Б"},
      {first with key := paymentKey (bill .redirected "В" 150 0)}] do
    if check (Flow.Examples.file [] {redirected := 150,refund := 200}) [.next,.next,.assign d] any then
      throwError "недопустимая уступка"
end Tests
end Title
end Flow
end Funds
end Agenda
end Round
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
