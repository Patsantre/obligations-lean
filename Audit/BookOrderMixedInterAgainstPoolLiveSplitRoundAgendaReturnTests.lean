import Lean.Elab.Command
import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaOutcome
import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaTests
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
namespace Checks
open Cases412 (day)
open Agenda.Examples (joint pay letterAt)
set_option maxHeartbeats 24000000

def bill (k : Kind) (receiver : String) (n i : Nat) : Transfer String :=
  ⟨"возврат/" ++ toString i,day (11+i),"10",k,"К",receiver,n⟩
def test (es : List Tag) (v : Evidence) (xs : List (Transfer String)) (check : Account String → Bool) :=
  Agenda.Examples.run Agenda.Examples.joint es (fun w => (recover Agenda.Examples.joint v xs w).any check)
def established (v : Finding) : Evidence := fun _ => some v

run_cmd do
  let early := [pay,letterAt]
  let late := [letterAt,pay]
  let fwd := bill .turnover "В" 350 0
  let refund := bill .excess "Д" 100 1
  let known := established {excess := 100}
  let right := established {redirected := 150,refund := 200,excess := 100}
  let fresh := bill .redirected "В" 150 0
  let rest := bill .refund "Д" 200 2
  let any := fun _ : Account String => true
  unless test early known [fwd,refund] (fun a =>
      outstanding a.ledger == 250 && a.ledger.paid == 450 && a.ledger.fresh == 0 &&
      due a.ledger.claims == 0) do throwError "повторное погашение"
  unless test late right [fresh,refund,rest] (fun a =>
      outstanding a.ledger == 450 && a.ledger.paid == 450 && a.ledger.fresh == 150 &&
      due a.ledger.claims == 0) do throwError "зачисление перенаправленной суммы"
  if test late (fun _ => none) [] any || test late (established {redirected := 151,refund := 200}) [] any then
    throwError "пробел или превышение"
  for bad in [[fwd,fwd],[fwd,{refund with id := fwd.id}],[{fwd with units := 351}],
      [{fwd with recipient := "Н"}],[{refund with sender := "Н"}],[{fwd with source := "нет"}],
      [fresh],[refund,fwd]] do
    if test early known bad any then throwError "неверное перечисление"
  let part := established {turnover := .deduct 50,excess := 100}
  unless test early part [{fwd with units := 75}] (fun a =>
    a.retained == 50 && due a.ledger.claims == 325 && outstanding a.ledger == 250) do
    throwError "частичная передача"
  let check := answer Agenda.Examples.joint known [refund] (fun a => a.ledger.paid)
  unless Agenda.Examples.stable Agenda.Examples.joint check == some true &&
    Agenda.Examples.stable Agenda.Examples.joint (answer Agenda.Examples.joint known [refund] (fun a => outstanding a.ledger)) == some false do
    throwError "устойчивость возврата"
end Checks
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
