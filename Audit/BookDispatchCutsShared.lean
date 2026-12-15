import Audit.BookDispatchCutsAudit
namespace Obligations.Audit.BookDispatchCuts
open IndependentGuarantee IndependentGuarantee.Variation IndependentGuarantee.Commencement
open BookPairCuts BookAutonomyCuts BookDispatch
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (m : Mode) (p : Point) (u : Pattern) (f : Finding)
local notation "Base" => BookPairCuts.shared part objected intact yes seq false true false .withoutConsent .transferred
local notation "T" => ordinal p
local notation "FileAt" => casesAt m T

def shared :=
  Base ∧ inspect FileAt = due u ∧ scan FileAt = f ∧
    (f = .ready ↔ (m = .send ∨ m = .hand) ∧ timely ⟨14,some T⟩)

local notation "At" => BookDispatchCuts.shared part objected intact yes seq m p

theorem decision105 : pattern m T = u ∧ check m T = f ↔ At u f := by
  have b := (BookPairCuts.examples105 part objected intact yes seq).2.2.1
  rw [shared,BookDispatchCuts.compare,scanExact,test]
  constructor
  · rintro ⟨rfl,rfl⟩
    refine ⟨b,rfl,rfl,?_⟩
    cases m <;> cases p <;> decide
  rintro ⟨_,h,e,_⟩
  exact ⟨(distinctRows ..).mp h,e⟩

theorem unique105 (h : At u f) (v : Pattern) (g : Finding) (k : At v g) : u = v ∧ f = g := by
  rw [← BookDispatchCuts.decision105] at h k
  exact ⟨h.1.symm.trans k.1,h.2.symm.trans k.2⟩

theorem timing105 (h : At u .ready) :
    strict ⟨14,some T⟩ (.exact stepTime) = .ok true ∧
    collect FileAt 3 4 = paymentTo 3 := by
  refine ⟨(timelyExact ..).mpr ((h.2.2.2.mp rfl).2),?_⟩
  have q := congrArg (fun z : Row => z.2.2) h.2.1
  rw [← BookDispatchCuts.decision105] at h
  rw [← h.1] at q
  have y := h.2
  cases m <;> cases p <;> first | exact q | contradiction

end Obligations.Audit.BookDispatchCuts
