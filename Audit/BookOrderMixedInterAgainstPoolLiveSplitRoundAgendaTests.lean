import Lean.Elab.Command
import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaAll
import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundTests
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
open Titles.Former.NoticeTests (legal)
open Round.Cases (sold claim wire postedTo paid)
open Cases412 (day)
set_option maxHeartbeats 24000000

def file (xs : List (Item String)) (ms : List (Mail String) := []) : File String :=
  ⟨⟨Round.Cases.base,day 6⟩,Scenarios.target,xs,ms⟩

def race := file [(1,sold 8 "Н" "В" 350),(2,Round.Cases.claim 10 "В" 150),(3,Round.Cases.claim 10 "Н" 150)]
def a := extra (day 10) 33 2
def b := extra (day 10) 33 3
def pay := extra (day 10) 32 2
def letterAt := arrival 1 (day 10)
def joint := file [(1,sold 8 "Н" "В" 350),(2,wire 10 "В" "К" 450)]
  [(1,Round.Cases.letter 8 "Н" "В" 10)]
def run (f : File String) (es : List Tag) (test : Journal String → Bool) :=
  (checkBook f .sarbash2016 test).run (legal es)
def stable (f : File String) (test : Journal String → Option Nat) (rule := constant true) :=
  robust f .sarbash2016 test (eventFile policy Cases.d true true).journal
    (receipts true) one (fun _ _ => true) (fun _ : Unit => rule) [()] [()]
def possible (f : File String) (test : Journal String → Bool) (rule := constant true) :=
  checkBoth f .sarbash2016 test (eventFile policy Cases.d true true).journal
    (receipts true) one (fun _ _ => true) (fun _ : Unit => rule) [()] [()]

run_cmd do
  let v := fun w => postedTo w "В"
  let cost := fun w : Journal String => some (offsets w)
  unless run race [a,b] (fun w => v w == some 150) && run race [b,a] (fun w => v w == some 50) do
    throwError "очередность после уступки"
  unless stable race cost == some true && stable race v == some false &&
      stable race v (prior a b) == some true do throwError "устойчивость"
  unless possible race (fun w => v w == some 150) == some true &&
      possible race (fun w => v w == some 50) == some true &&
      possible race (fun w => v w == some 150) (prior b a) == some false do
    throwError "заданный порядок"
  unless stable race cost (both (prior a b) (prior b a)) == some false do throwError "цикл"
  let early := fun w => Round.Cases.paid w == [(350,0,100)]
  let late := fun w => Round.Cases.paid w == [(0,350,100)]
  unless run joint [pay,letterAt] early && run joint [letterAt,pay] late &&
      stable joint (fun w => some (credits w)) == some false &&
      stable joint (fun w => some (credits w)) (prior pay letterAt) == some true do
    throwError "платёж и письмо"
  if run (file [(1,sold 8 "Н" "В" 350),(1,Round.Cases.claim 10 "В" 150)]) [] (fun _ => true) then
    throwError "повтор номера"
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
