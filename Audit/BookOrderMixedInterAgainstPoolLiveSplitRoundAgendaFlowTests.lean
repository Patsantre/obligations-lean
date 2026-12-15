import Lean.Elab.Command
import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowClassify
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
namespace Funds
namespace Flow
namespace Examples
open ChargeTests BookSanctionTests
open Titles.Former.NoticeTests (legal)
open Cases412 (day)
open Funds.Checks (bill established)
set_option maxHeartbeats 24000000

def file (xs : List (Item String)) (v : Finding) (notified := true) : File String :=
  ⟨⟨Round.Cases.base,day 6⟩,Scenarios.target,established v,
    [(1,.ordinary (Round.Cases.sold 8 "Н" "В" 350)),(2,.ordinary (Round.Cases.wire 10 "В" "К" 450))] ++ xs,
    if notified then [(1,Round.Cases.letter 8 "Н" "В" 9)] else []⟩

def half : Round.Event String :=
  let p := Cases412.resale
  .transfer {proposal := {p with id := "доля",move := {p.move with fromParty := "В",toParty := "Г",effective := day 11}},scope := {principal := .fraction 1 2}}

def later (x : Round.Event String) (n : Nat) :=
  file [(3,.ordinary x),(4,.send (bill .redirected "В" n 0)),
    (5,.send (bill .excess "Д" 100 1)),(6,.ordinary (Round.Cases.claim 13 "В" 150)),
    (7,.send (bill .refund "Д" (350-n) 3)),(8,.ordinary (Round.Cases.claim 15 "Г" 180))]
    {redirected := n,refund := 350-n,excess := 100}

def a := extra (day 11) 31 3
def b := extra (day 11) 37 4
def check (f : File String) (es : List Tag) (test : State String → Bool) :=
  (checkBook f .sarbash2016 test).run (legal es)
def status (f : File String) (observe : State String → Option Nat) (rule := constant true) :=
  diagnose f .sarbash2016 observe (eventFile policy Cases.d true true).journal
    (receipts true) one (fun _ _ => true) (fun _ : Unit => rule) [()] [()]

def result (v g : Nat) (w : State String) :=
  due w.debts == 0 && volume w.sent == 450 && newCash w.sent == 150 &&
    Round.Cases.postedTo w.book "В" == some v && Round.Cases.postedTo w.book "Г" == some g &&
    openAmount w.book == 250

run_cmd do
  let f := later half 150
  unless check f [a,b] (result 25 175) && check f [b,a] (result 100 100) do
    throwError "очередность передачи денег и уступки"
  let observe := fun w : State String => Round.Cases.postedTo w.book "В"
  unless status f observe == some .varies && status f (fun w => some (offsets w.book)) == some .determined &&
      status f observe (prior b a) == some .determined do throwError "устойчивость"
  let bad := later (Round.Cases.sold 11 "В" "Г" 220) 150
  unless status bad observe == some .gap && status bad observe (prior b a) == some .determined do
    throwError "перечисление сверх оставленной доли"
  let protectedSale := file [(3,.ordinary (Round.Cases.sold 11 "Н" "Г" 100)),
    (4,.send (bill .turnover "В" 350 0)),(5,.send (bill .excess "Д" 100 1))]
    {excess := 100} false
  unless status protectedSale (fun w => some (openAmount w.book)) == some .determined &&
    check protectedSale [a,b] (fun w => openAmount w.book == 250 && newCash w.sent == 0) do
    throwError "повторное погашение"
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
