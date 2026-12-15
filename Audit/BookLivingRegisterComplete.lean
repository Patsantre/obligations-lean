import Audit.BookLivingRegisterCross
namespace Obligations.Audit.BookLivingRegister
open BookChoiceGroups PaymentAllocation MaintenancePayments
open PersonalLiquidationConsistency (Sequence)
open BookRemedyRegister (exampleFile)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option quotPrecheck false




def pair : BookLiving.Pair Nat :=
  ⟨7,8,.lifetimeMaintenance,by decide,10,BookLiving.two,BookLiving.three,BookLiving.two,
    1,3,by decide,fun _ => 1,fun s => if s = .first then some 19 else none⟩
def award := pair.makeAward.toOption.get (by rfl)
def sample (u : Direction Side) : Case := (BookYieldRegister.one,⟨award,[],u⟩)
def one := sample .absent
def late := sample .late
def early := sample (.atPayment .second)
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Sheet" => fun i j => shared part objected intact yes seq 15 (exampleFile 6)
  none Bill single [] [] i j true (12,15) none







theorem examples105 :
    (Sheet) one [late] ∧ (Sheet) early [] ∧ ¬ (Sheet) one [early] ∧
    totals one .separate = (.known 15,.known 10) ∧
    totals one .carry = (.known 15,.known 15) ∧
    totals one .terms = (.known 19,.known 15) ∧
    cut (result one) .carry (some 2) 3 = some ⟨7,8,.known ⟨⟨16,0⟩,4⟩,.known 0,.known 15⟩ ∧
    cut (result one) .carry (some 3) 3 = some ⟨7,8,.known ⟨⟨16,4⟩,0⟩,.known 0,.known 12⟩ ∧
    cut (result one) .terms (some 2) 3 = cut (result one) .terms (some 3) 3 ∧
    (cut (result early) .carry (some 2) 3).map Snapshot.journal = some (.pending .advanceNeedsTerms) := by
  simp only [← decision105]
  decide

theorem boundary105 :
    (Sheet) one [late] ∧
    cut (result one) .terms (some 2) 2 ≠ cut (result one) .terms (some 3) 2 ∧
    (∃ z, max (10*3) (10*2) = z*2 ∧ z ≤ 15) ∧
    MaintenanceConsistency.bookedTotal ⟨⟨20,0⟩,0⟩ = sum (file late .terms (some 3)).transfers 3 ∧
    award.claimAsOf (file late .terms (some 3)).transfers .second 3 =
      .ok (Money.paymentDuty 7 8 id 15) := by
  have ok := (examples105 part objected intact yes seq).1
  refine ⟨ok,?_,?_⟩
  · have c : BookFXRegister.conditional (bank late) none := by
      exact ⟨⟨⟨2,3,by decide⟩,[BookFXRegister.low,BookFXRegister.high],none⟩,rfl,rfl⟩
    exact (separated105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] []
      one [late] true (12,15) none ok late (by simp) .terms none c 2 3 2
      (by unfold BookFXRegister.inside; decide) (by unfold BookFXRegister.inside; decide) (by decide) (by decide) (by decide)).mpr ⟨⟨⟨0,0⟩,0⟩,rfl⟩
  exact claim105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] []
    one [late] true (12,15) none ok late (by simp) pair rfl (some 3) (by decide) 3
    (by decide) ⟨⟨20,0⟩,0⟩ rfl 15 rfl

end Obligations.Audit.BookLivingRegister
