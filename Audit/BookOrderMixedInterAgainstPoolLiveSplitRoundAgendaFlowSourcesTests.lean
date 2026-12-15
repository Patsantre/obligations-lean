import Lean.Elab.Command
import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowPrefix
import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTests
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
namespace Examples
open Cases412 (day)
open Funds.Checks (bill)
set_option maxHeartbeats 24000000

def two (tail : List (Item String)) :=
  file ([(3,.send (bill .refund "Д" 50 0)),
    (4,.ordinary (Round.Cases.wire 12 "В" "К" 450))] ++ tail)
    {redirected := 150,refund := 200,excess := 100}

def fromSecond (x : Funds.Transfer String) := {x with source := "12"}

run_cmd do
  let refund := bill .refund "Д" 160 2
  let over := two [(5,.send refund)]
  let correct := two [(5,.send (fromSecond refund))]
  let any := fun _ : State String => true
  if check over [] any then throwError "общие деньги подменили остаток по первой квитанции"
  unless check correct [] (fun z =>
      claimsFor (paymentKey refund) z.debts == 150 &&
      claimsFor (paymentKey (fromSecond refund)) z.debts == 40 &&
      paidFor (paymentKey refund) z.sent == 50 && due z.debts == 690) do
    throwError "остатки двух возвратов"
  let early := {refund with time := day 9}
  if check (file [(3,.send early)] {refund := 200}) [] any then
    throwError "перечисление до поступления"
  let x := bill .excess "Д" 50 2
  for bad in [{x with id := "12"},{x with id := "возврат/0"},{x with sender := "Н"},
      {x with recipient := "В"},{x with source := "нет"},{x with units := 101}] do
    if check (two [(5,.send bad)]) [] any then throwError "подмена назначения или номера"
  let f := file [(3,.send (bill .redirected "В" 100 0)),
    (4,.ordinary (Round.Cases.sold 12 "В" "Г" 180)),
    (5,.send (bill .redirected "В" 50 2)),(6,.ordinary (Round.Cases.claim 14 "В" 200))]
    {redirected := 150,refund := 200,excess := 100}
  unless check f [] (fun w => Round.Cases.postedTo w.book "В" == some 20 &&
    amount "Г" w.book.page.record.sheet == 180 && volume w.sent == 150 && due w.debts == 300) do
    throwError "два перечисления между уступками"
end Examples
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
