import Lean.Elab.Command
import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleDateAudit
import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleTests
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
namespace Tests
open Cases412 (day)
open Funds.Checks (bill)
open Titles.Former.NoticeTests (legal)
open ChargeTests BookSanctionTests
set_option maxHeartbeats 42000000

def key := Title.Tests.key
def first : Sale String := ⟨1,day 11,Title.Tests.first,none⟩
def second : Sale String := ⟨2,day 12,Title.Tests.second,some "I"⟩

def letter (s : Sale String) (d : Nat) : Dated.Letter String :=
  ⟨s.number,s.deed.key,{deal := s.deed.id,right := "10",sender := s.deed.seller,addressedTo := "К",namedCreditor := s.deed.buyer,identifiesScope := true,form := .signedPaper,sent := s.time,delivery := .received (day d)}⟩

def exampleFile (n : Nat) (who : String) (ns : List (Dated.Letter String)) : CaseFile String :=
  {base := Flow.Examples.file [(3,.send (bill .refund "Д" n 2))]
      {redirected := 150,refund := 200,excess := 100}
   sales := [first]
   letters := ns
   orders := [⟨"возврат/2",who,some "I",.all⟩]}

def atDay := letter first 13
def arrival := delivery atDay (day 13)
def payment := Flow.tag (3,.send (bill .refund "Д" 100 2))
def check (f : CaseFile String) (es : List Tag) (t : Dated.Report String → Bool) :=
  (Dated.inspectBook f .sarbash2016 t).run (legal es)

def result (credit turn : Nat) (u : Dated.Report String) :=
  postedAt u.journal key paid == credit && postedAt u.journal key onward == turn &&
    postedAt u.journal key mistaken == 100-credit &&
    amountAt u.journal key == 200-credit && due u.register.core.debts == 450-credit &&
    openAmount u.register.core.book == 600

def universal (f : CaseFile String) (t : Dated.Report String → Bool) (rule := constant true) :=
  Title.verify (eventFile policy Cases.d true true).journal (receipts true) OrderAudit.one
    (fun _ _ => true) (fun _ : Unit => rule) [()] [()] (Dated.inspectBook f .sarbash2016 t)

run_cmd do
  let f := exampleFile 100 "Д" [atDay]
  unless check f [arrival,payment] (result 0 0) && check f [payment,arrival] (result 100 100) do
    throwError "доставка и выплата в один день"
  unless universal f (fun w => result 0 0 w || result 100 100 w) &&
      universal f (result 100 100) (prior payment arrival) &&
      !(universal f (result 100 100)) do throwError "единый порядок"
  unless check (exampleFile 100 "А" [atDay]) [arrival,payment] (result 100 0) do
    throwError "платёж держателю"
  let unknown := {atDay with notice.delivery := .unproved}
  let any := fun _ : Dated.Report String => true
  if check (exampleFile 100 "Д" [unknown]) [] any then throwError "неопределённость доставки"
  unless check (exampleFile 100 "А" [unknown]) [] (result 100 0) do throwError "неважная доставка"
  let late := letter first 14
  unless check (exampleFile 100 "Д" [late]) [] (result 100 100) do throwError "поздняя доставка"
  let early := letter first 12
  unless check (exampleFile 100 "Д" [early]) [] (result 0 0) do throwError "ранняя доставка"
  let wrong := {early with key := paymentKey (bill .excess "Д" 1 2)}
  unless check (exampleFile 100 "Д" [wrong]) [] (result 100 100) do throwError "иное основание"
  let b := exampleFile 50 "А" [early]
  let two := {b with sales := [second,first],orders := [⟨"возврат/2","А",some "II",.all⟩]}
  unless check two [] (fun u => left u.journal.stock (key,some "II") == 20 &&
      postedAt u.journal key onward == 50) do throwError "последнее известное звено"
  if check {two with sales := [{second with time := day 8},first]} [] any ||
      check {two with sales := [{second with parent := none},first]} [] any ||
      check {two with sales := [first]} [] any || check (exampleFile 151 "Д" []) [] any then
    throwError "источник доли"
end Tests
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
