import Audit.BookBalanceCutsComplete
import Audit.BookIndemnifyTests
import Audit.BookMixedRiskTests
namespace Obligations.Audit.BookFaultCuts
open Damages BookMixedRisk
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option quotPrecheck false

open Responsibility

def checked (a b : Evidence) := Care.mk a b

def careful (a b : Evidence) : Responsibility.Case Unit Nat :=
  {ref := ⟨(),(),(),4,5,t 2⟩,closed := some (t 7),
   factsAt := fun _ => {wrongful := yes,inBusiness := yes,care := checked a b}}

theorem business (a b : Evidence)
    (x : a.atTime (t 7) = some true) (y : b.atTime (t 7) = some true) :
    (careful a b).decide (t 7) (t 7) = .businessRisk :=
  businessCareAlone (checked a b) (t 7) ((BookPointLoss.care a b (t 7)).mpr ⟨x,y⟩)

def assessAt (business careful : Bool) (retained payment : Nat) :=
  (BookMixedRisk.award business careful BookMixedRisk.shared 2600 retained payment).map
    fun x => (x.furtherReduction404,x.damages)

theorem reduction (retained payment : Nat) (strict : retained < 2600) :
    assessAt false false retained payment = .ok (2600-retained,retained-payment) ∧
    assessAt true true retained payment = .ok (2600-retained,retained-payment) ∧
    assessAt false true retained payment = .ok (0,0) := by
  have h := BookMixedRisk.mandatory 2600 retained payment strict
  refine ⟨h.1,h.2,?_⟩
  rw [assessAt,(sameReduction BookMixedRisk.shared 2600 retained payment).2.2.2]
  rfl

theorem closure (n : Nat) :
    (BookPointLoss.fault (some (BookPointLoss.date 5)) .pending .pending).decide
      (BookPointLoss.date 2) (BookPointLoss.date 4) = .pending ∧
    (BookPointLoss.fault (some (BookPointLoss.date 5)) .pending .pending).decide
      (BookPointLoss.date 2) (BookPointLoss.date 5) = .faultNotRebutted ∧
    (LimitTerms.mk (Ref.mk 1 2 3 (4 : Nat) 5 (BookPointLoss.date 2)) none
      (some ⟨6,BookPointLoss.date 1,n,BookPointLoss.no,BookPointLoss.no,
        .decided true (BookPointLoss.date 2),BookPointLoss.no,none⟩)).clauseStatus
        (BookPointLoss.date 2) (BookPointLoss.date 3) = .void401 :=
  ⟨BookPointLoss.burden.1,BookPointLoss.burden.2.1,BookPointLoss.intent n⟩

def staff (a b c : Option Bool) := BookStaff.run .employee a b c none none
def contractor (rule : Option Bool) := BookDelegate.address .existsButNotKnowable rule none

theorem route (a b c rule : Option Bool) :
    staff a b c = 10 ∧ contractor rule = 10 ↔
      a = some true ∧ b = some true ∧ c = some true ∧ rule = some false := by
  rw [staff,contractor,BookStaff.classified,BookDelegate.routing]
  cases a <;> cases b <;> cases c <;> cases rule <;>
    repeat' first | decide | cases ‹Bool›

end Obligations.Audit.BookFaultCuts
