import Lean.Elab.Command
import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleDateReviewAudit
import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleDateRepeatTests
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
namespace Dated
namespace Review
namespace Tests
open Cases412 (day)
open Dated.Tests (letter first exampleFile atDay arrival payment key)
open Titles.Former.NoticeTests (legal)
open ChargeTests BookSanctionTests
set_option maxHeartbeats 45000000

def sourceId := "возврат/2"
def bill (n time : Nat) (kind := Kind.refund) (toParty := "К") : Item String :=
  (time,⟨"исполнение/" ++ toString time,day time,sourceId,kind,"Д",toParty,n⟩)

def proof (n : Nat) : Basis := fun id => if id = sourceId then some n else none
def missing : Basis := fun _ => none
def early := exampleFile 100 "Д" [Dated.Tests.letter Dated.Tests.first 12]
def late := exampleFile 100 "Д" [Dated.Tests.letter Dated.Tests.first 14]
def uncertain := exampleFile 100 "Д" [{atDay with notice.delivery := .unproved}]

def check (f : CaseFile String) (b : Basis) (xs : List (Item String)) (es : List Tag := []) :=
  evaluate f .sarbash2016 b xs (legal es)

def failure (z : Except Issue (Result String)) (e : Issue) :=
  match z with
  | .error i => decide (i = e)
  | .ok _ => false

def answer (credit owed sent kept : Nat) (z : Result String) :=
  amountAt z.book.journal Dated.Tests.key == 200-credit && due z.book.register.core.debts == 450-credit &&
  openAmount z.book.register.core.book == 600 && due z.account.debts == owed &&
  volume z.account.sent == sent && z.opening.retained == kept

def allOrders (f : CaseFile String) (b : Basis) (xs : List (Item String))
    (test : Result String → Bool) (rule := constant true) :=
  Title.verify (eventFile policy Cases.d true true).journal (receipts true) OrderAudit.one
    (fun _ _ => true) (fun _ : Unit => rule) [()] [()] (Review.inspectBook f .sarbash2016 b xs test)

run_cmd do
  let schedule := [bill 50 16,bill 20 14]
  unless (check early (proof 80) schedule).toOption.any (answer 0 10 70 20) &&
      allOrders early (proof 80) schedule (answer 0 10 70 20) do throwError "частичный возврат"
  unless failure (check early missing []) (.finding sourceId) &&
      (check early (proof 0) []).toOption.any (answer 0 0 0 100) &&
      failure (check early (proof 101) []) (.cap sourceId) do throwError "основание возврата"
  unless failure (check uncertain missing []) (.notice sourceId) &&
      failure (check (exampleFile 151 "Д" []) missing []) (.terms sourceId) &&
      failure (check {early with sales := []} missing []) (.source sourceId) &&
      failure (check {early with sales := [Dated.Tests.first,Dated.Tests.first]} missing []) .input do
    throwError "диагностика"
  let through := bill 100 15 .turnover "А"
  unless (check late missing [through]).toOption.any (answer 100 0 100 0) do
    throwError "передача держателю"
  let x := bill 50 15
  for bad in [through,bill 0 14,bill 81 15,bill 50 12,
      (15,{x.2 with id := sourceId}),(15,{x.2 with source := "нет"}),
      (15,{x.2 with sender := "А"}),(15,{x.2 with recipient := "А"})] do
    unless failure (check early (proof 80) [bad]) (.remittance bad.2.id) do
      throwError "подмена выплаты"
  unless failure (check early (proof 80) [x,bill 31 16]) (.remittance (bill 31 16).2.id) &&
      failure (check late (proof 100) [x]) (.remittance x.2.id) do throwError "повторное взыскание"
  let y := bill 80 13
  unless (check early (proof 80) [y] [Dated.Tests.payment,Review.tag y]).toOption.any (answer 0 0 80 20) &&
      failure (check early (proof 80) [y] [Review.tag y,Dated.Tests.payment]) (.remittance y.2.id) do
    throwError "порядок в один день"
  let same := exampleFile 100 "Д" [atDay]
  unless allOrders same (proof 100) [bill 100 15] (answer 0 0 100 0)
      (prior Dated.Tests.arrival Dated.Tests.payment) &&
      !(allOrders same (proof 100) [bill 100 15] (answer 0 0 100 0)) do
    throwError "смена основания при изменении порядка"
end Tests
end Review
end Dated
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
