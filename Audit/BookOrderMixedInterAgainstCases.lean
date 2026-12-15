import Audit.BookOrderMixedInterAgainstJoint
import Audit.BookOrderMixedInterHolderFormerCases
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
namespace Cases412
open Titles.Former.NoticeTests (sale mail legal)
open ExamplesPay (big little)
open BatchLiabilityTests (advance duty)
def day (i : Nat) : Moment := ⟨i,0⟩
def counterDebt (due : Nat) : Security.Installments String String :=
  ⟨"возврат","К","Д",0,500,[⟨due,500⟩],by simp,[]⟩

def book (due : Nat) : Ledger String := {duties := [duty "аванс" (counterDebt due)]}
def rub := "рубль"
def principal : Setoff.Claim String :=
  {target := sale.source.target,subject := .money rub,term := .dated [⟨day 1,1000⟩]}
def statement (due : Nat) (who : String) : Setoff.Notice String :=
  {id := "А",declarant := "Д",recipient := who,delivery := .received 6,limit := some 300,
   active := Setoff.Claim.ofInstallments "аванс" rub (counterDebt due),passive := principal}

def sample (due : Nat) (xs : Queue String) :=
  OriginSale.dossier sale rub (day 0) (day 7) 1 xs (book due)
    ⟨"возврат",(statement due "Н").active.target,day 0,true⟩ (statement due "Н")

def resale : Transfer String :=
  {id := "повтор",move := ⟨"цена","Д","Н","В",day 4⟩,route := .agreement true true}
def again : Titles.Former.Letter String :=
  {mail with deal := "повтор",sender := "Н",namedCreditor := "В",sent := day 4,delivery := .received (day 5)}
def wire (id : Nat) (payee : String) (n : Nat) (d := 5) : Nat × PaymentRow String :=
  (id,⟨"цена",toString id,day d,.payAllocated ⟨"Д",payee,.money rub,n,false⟩ 0⟩)

def sequence (who : String) (n : Nat) (due := 1) : File String :=
  {sample due [] with more := [(79,⟨resale,none⟩)],statement := statement due "В",cash := [wire 10 who n],letters := [(9,{mail with delivery := .received (day 4)}),(10,again)]}
def letter := Titles.Former.arrival 10 (day 5)
def receipt := money (wire 10 "Н" 800)
def earliest := move sale.id sale.proposal
def previous := Titles.Former.arrival 9 (day 4)
def next := move 79 resale
def totals (holder : String) (prior used left : Nat) (z : Output String) :=
  decide (z.holder = holder ∧ z.holderBefore = prior ∧ z.applied = used ∧ z.holderRemaining = left)
def probe (f : File String) (es : List Event) (mode := AssignedSetoff.Reading.sarbash2016) :=
  let a := input f mode (stamp (keys f) (legal es))
  (read a).map fun v => v.map fun z =>
    (z.holder,z.holderBefore,z.applied,z.holderRemaining,(remaining a z).toOption)
end Cases412
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
