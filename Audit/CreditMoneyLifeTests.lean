import Audit.CreditMoneyLifeReview
import Audit.CreditMoneyCalendarTests

namespace Obligations.Audit.CreditMoneyLifeTests
open CreditMoneyCatalog CreditMoneyLife CreditMoneyLifeSeries
open BatchCounterExample (loan)
open BatchCounterCreditTests (cash)
open Discharge
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

def duty (name : String) (start : Nat) : Duty String String :=
  let plan : Security.Installments String String :=
    ⟨"возврат","К","Д",start,5,[⟨7,5⟩],by decide,[]⟩
  ⟨{schedule := Delay.Schedule.ofInstallments name "просрочка" plan 8 ⟨12,0⟩},true⟩

def slice (day : Nat) (ds : List (Duty String String)) (rs : List (Discharge.Record String String)) :
    Slice String :=
  ⟨{duties := duty "аренда" 1 :: ds,records := rs},⟨day,0⟩,[],
    BatchCounterCredit.accounting _ _ [] (by intro k d c _ _ p m; contradiction)⟩

def early := slice 2 [] []
def old := slice 5 [] []
def silent := slice 11 [] []
def rentOnly := slice 10 [] []
def start := duty "заём" 4
def prior := {BatchCounterCreditMix.prior with extent := .part ⟨0,2⟩}
def partialPay := slice 9 [start] [cash 9 0 3,prior]
def lastPay := {(cash 10 3 5) with id := "доплата"}
def paid := slice 10 [start] [lastPay,cash 9 0 3,prior]
def reappears := slice 12 [start] [lastPay,cash 9 0 3,prior]

theorem dynamic : check .designated [early,partialPay,paid,silent] = true ∧
    check .whole [early,partialPay,paid,silent] = true := ⟨rfl,rfl⟩

theorem initialPayment :
    ∃ a b, run .designated none (State.waiting (k := loan.target)) [early,partialPay] =
      some [.waiting,.live a (fun _ => ⟨1,2,2⟩)] ∧
    run .whole none (State.waiting (k := loan.target)) [early,partialPay] =
      some [.waiting,.live b (fun _ => ⟨3,0,0⟩)] := by
  exact ⟨_,_,rfl,rfl⟩

theorem removedEarly :
    check .designated [early,partialPay,rentOnly] = false ∧
    check .whole [early,partialPay,rentOnly] = false := ⟨rfl,rfl⟩

theorem afterOpening : check .designated [old,partialPay] = false := rfl
theorem repeated : check .whole [early,partialPay,paid,silent,reappears] = false := rfl

theorem orphan : check .designated [early,CreditMoneyScanTests.orphan] = false := rfl

theorem previous : CreditMoneyScan.scan [early,partialPay,paid,silent] =
    some ⟨⟨2,0⟩,loan.target,.absent⟩ := rfl

open CreditMoneyLifeReview

theorem gaps :
    review .whole [early,partialPay,rentOnly] = some ⟨⟨10,0⟩,some loan.target,.omitted 2 0⟩ ∧
    review .designated [old,partialPay] = some ⟨⟨9,0⟩,some loan.target,.earlierGap ⟨4,0⟩⟩ ∧
    review .whole [early,partialPay,paid,silent,reappears] =
      some ⟨⟨12,0⟩,some loan.target,.returned⟩ ∧
    review .whole [early,partialPay,paid,silent] = none :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem existing :
    review .designated [CreditMoneyScanTests.morning,CreditMoneyScanTests.noon,
      CreditMoneyScanTests.endDay] = none ∧
    review .whole [CreditMoneyScanTests.late,CreditMoneyScanTests.noon] =
      some ⟨⟨8,0⟩,some BatchCounterExample.rent.target,
        .unreadable (.failure (.factNeeded "зачёт/2/2з/0"))⟩ := ⟨rfl,rfl⟩

end Obligations.Audit.CreditMoneyLifeTests
