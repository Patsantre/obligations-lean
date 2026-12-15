import Lean.Elab.Command
import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundJoint
import Audit.BookOrderMixedInterAgainstPoolLiveSplitTests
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
namespace Cases
open Cases412 (day rub)
open Pool.Examples (paidAfter issue)
open Scenarios (target)
open ChargeTests BookSanctionTests
set_option maxHeartbeats 24000000

def completeFile (f : Batch String) :=
  let ds := f.counter.duties.map fun d => {d with case.schedule.completeThrough := day 30}
  {f with counter.duties := ds}
def base := completeFile (paidAfter 0 300)
def sold (d : Nat) (a c : String) (n : Nat) : Event String :=
  let p := Cases412.resale
  .transfer {proposal := {p with id := "продажа/" ++ toString d, move := {p.move with fromParty := a,toParty := c,effective := day d}}, scope := {principal := .amount n}}
def wire (d : Nat) (a c : String) (n : Nat) : Event String :=
  .wire ⟨toString d,day d,a,⟨"Д",c,.money rub,n,false⟩⟩
def claim (d : Nat) (who : String) (n : Nat) : Event String :=
  .offset (Pool.Examples.issue ("зачёт/" ++ who) "поставка" who d n)
def letter (d : Nat) (a c : String) (atDay : Nat) : Letter String :=
  {deal := "продажа/" ++ toString d,right := "цена",sender := a,addressedTo := "Д",
   namedCreditor := c,identifiesScope := true,form := .signedPaper,sent := day d,
   delivery := .received (day atDay)}
def script (xs : List (Event String)) (ns : List (Letter String) := []) : Script String :=
  ⟨target,xs,ns⟩

def test (f : Batch String) (x : Script String) (p : Journal String → Bool) :=
  Samples.verify f [] fun z => (launch ⟨f,day 6⟩ x z).any p

def amounts (w : Journal String) (a b : Nat) :=
  amount "Н" w.page.record.sheet == a && amount "В" w.page.record.sheet == b
def postedTo (w : Journal String) (who : String) :=
  (w.page.lines.find? (fun l => l.plan.a.history.notice.recipient == who)).map
    (fun l => used l.plan l.out)
def paid (w : Journal String) :=
  w.receipts.map (fun r => (r.credited,r.misdirected,r.excess))

run_cmd do
  let sale := sold 8 "Н" "В" 350
  let x := script [sale,claim 10 "В" 150,claim 11 "Н" 150]
  if test (paidAfter 0 300) x (fun _ => true) then throwError "неполная выписка"
  unless test base x (fun w => amounts w 200 200 && postedTo w "Н" == some 50 &&
    postedTo w "В" == some 150) do throwError "общий актив после дробления"
  let y := script [sale,claim 10 "Н" 150,claim 11 "В" 150]
  unless test base y (fun w => amounts w 100 300) do throwError "смена очереди"
  let sent := [sale,wire 10 "В" "К" 450]
  unless test base (script sent) (fun w => amounts w 250 0 && paid w == [(350,0,100)]) do
    throwError "прежний кредитор"
  let n := letter 8 "Н" "В" 9
  unless test base (script sent [n]) (fun w => amounts w 250 350 && paid w == [(0,350,100)]) do
    throwError "получено уведомление"
  if test base (script sent [{n with delivery := .unproved}]) (fun _ => true) then
    throwError "не снята неопределённость доставки"
  let connected := [sale,sold 9 "В" "Г" 180,wire 10 "Г" "В" 100,claim 11 "Г" 150,claim 12 "В" 150]
  let prior := letter 8 "Н" "В" 9
  let next := letter 9 "В" "Г" 10
  unless test base (script connected [prior]) (fun w => paid w == [(100,0,0)] &&
      postedTo w "Г" == some 80 && postedTo w "В" == some 120) do throwError "промежуточный кредитор"
  unless test base (script connected [prior,next]) (fun w => paid w == [(0,100,0)] &&
      postedTo w "Г" == some 150 && postedTo w "В" == some 50) do throwError "уведомление по второй доле"
  if test base (script [sale,claim 10 "В" 40,claim 11 "В" 40]) (fun _ => true) then
    throwError "повтор заявления"

def stableValue (f : Batch String) (x : Script String) (read : Journal String → Nat) :=
  let d : Docket String := ⟨f,day 6⟩
  robust d .sarbash2016 (view d x read) (eventFile policy Cases.d true true).journal
    (receipts true) one (fun _ _ => true) (fun _ : Unit => constant true) [()] [()]

run_cmd do
  let f := completeFile (Pool.Examples.race 300 300)
  let x := script [sold 8 "Н" "Г" 300,wire 9 "Г" "Г" 50,claim 10 "Г" 200]
  unless stableValue f x (fun w => amount "Г" w.page.record.sheet) == some true &&
    stableValue f x (fun w => amount "Н" w.page.record.sheet) == some false do
    throwError "устойчивость после новой уступки"
end Cases
end Round
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
