import Lean.Elab.Command
import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaClassify
import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaReturnTests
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
namespace Examples
open ChargeTests BookSanctionTests
set_option maxHeartbeats 24000000

def status (f : File String) (observe : Journal String → Option Nat) (rule := constant true) :=
  diagnose f .sarbash2016 observe (eventFile policy Cases.d true true).journal
    (receipts true) one (fun _ _ => true) (fun _ : Unit => rule) [()] [()]

run_cmd do
  let obs := fun w => Round.Cases.postedTo w "В"
  unless status race obs == some .varies &&
    status race obs (prior b a) == some .determined &&
    status race obs (both (prior a b) (prior b a)) == some .impossible do
    throwError "различение очерёдности и отсутствия порядка"
  let unknown := Funds.answer Agenda.Examples.joint (fun _ => none) [] (fun a => a.retained)
  unless status Agenda.Examples.joint unknown == some .gap do throwError "нет основания для возврата"
  let decision := Funds.Checks.established {excess := 100}
  let refund := Funds.Checks.bill .excess "Д" 100 0
  let paid := Funds.answer Agenda.Examples.joint decision [refund] (fun a => a.ledger.paid)
  let left := Funds.answer Agenda.Examples.joint decision [refund] (fun a => Funds.outstanding a.ledger)
  unless status Agenda.Examples.joint paid == some .determined &&
    status Agenda.Examples.joint left == some .varies do throwError "различение сумм"
  let transfer := Funds.Checks.bill .turnover "В" 350 0
  let onlyEarly := Funds.answer Agenda.Examples.joint decision [transfer] (fun a => a.ledger.paid)
  unless status Agenda.Examples.joint onlyEarly == some .gap &&
    status Agenda.Examples.joint onlyEarly (prior pay letterAt) == some .determined do
    throwError "пропущен порядок без подтверждения"
end Examples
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
