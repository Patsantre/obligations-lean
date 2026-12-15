import Lean.Elab.Command
import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleDateReviewUniversal
import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleDateReviewTests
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
open ChargeTests BookSanctionTests
set_option maxHeartbeats 45000000

def universalStatus (f : CaseFile String) (b : Basis) (xs : List (Item String))
    (want : Option Issue) (rule := constant true) :=
  Title.verify (eventFile policy Cases.d true true).journal (receipts true) OrderAudit.one
    (fun _ _ => true) (fun _ : Unit => rule) [()] [()] (Review.status f .sarbash2016 b xs want)

run_cmd do
  let ambiguous := some (Issue.notice sourceId)
  unless universalStatus uncertain missing [] ambiguous &&
      universalStatus uncertain (proof 101) [bill 120 11] ambiguous &&
      !(universalStatus uncertain missing [] none) do throwError "устойчивый конфликт"
  let same := Dated.Tests.exampleFile 100 "Д" [Dated.Tests.atDay]
  let pending := some (Issue.finding sourceId)
  unless !(universalStatus same missing [] pending) &&
      !(universalStatus same missing [] none) &&
      !(universalStatus same missing [] ambiguous) &&
      universalStatus same missing [] pending (prior Dated.Tests.arrival Dated.Tests.payment) &&
      universalStatus same missing [] none (prior Dated.Tests.payment Dated.Tests.arrival) do
    throwError "неизвестный порядок и спорная доставка"
  let impossible := prior Dated.Tests.payment Dated.Tests.payment
  if universalStatus uncertain missing [] ambiguous impossible then throwError "пустое множество порядков"
  let x := bill 30 14
  let y := bill 30 15
  unless universalStatus early (proof 60) [x,y] none &&
      universalStatus early (proof 59) [x,y] (some (.remittance y.2.id)) &&
      universalStatus early (proof 101) [] (some (.cap sourceId)) &&
      universalStatus early missing [] pending do throwError "сумма и основание"
  let dup := (y.1,{y.2 with id := x.2.id})
  unless failure (check early (proof 100) [x,dup]) (.remittance x.2.id) &&
      failure (check early (proof 100) [x,x]) .input do throwError "повтор номера"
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
