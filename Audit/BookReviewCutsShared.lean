import Audit.BookReviewCutsLimit
namespace Obligations.Audit.BookReviewCuts
open IndependentGuarantee IndependentGuarantee.Presentation IndependentGuarantee.Examination
open Surety (Moment)
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (limit days : Option Nat) (x y : Nat)
local notation "F" => proper limit days
local notation "G" => terms limit days

def shared :=
  BookDispatchCuts.shared part objected intact yes seq .send .two .intervening .ready ∧
  meets limit ∧ stable packet now chosen ∧ interval F G ⟨32,1⟩ x y ∧
  (∀ r, review F = .ok (some r) → r.documentary = .complete ⟨30,5⟩ ⟨32,1⟩ ∧
    fromPaper F 17 now = .ok (r.documentary,r.outstanding)) ∧
  (∀ last, promptnessFrom ⟨32,1⟩ (some ⟨32,1⟩) now last = .timely)

local notation "At" => BookReviewCuts.shared part objected intact yes seq

theorem decision105 :
    ((F).filingStatus 17 now = .ok (.complete ⟨30,5⟩ ⟨32,1⟩) ∧
    (schedule F 17 now).map dates = .ok (some (x,y))) ↔ At limit days x y := by
  rw [submission,exactDates]
  constructor
  · rintro ⟨m,u,v⟩
    refine ⟨(BookDispatchCuts.examples105 part objected intact yes seq).2.1,
      m,u,v,?_,fun last => (prompt last).2⟩
    intro r h
    have a := accepted limit days r h
    exact ⟨a.1.mpr m,a.2⟩
  exact fun h => ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩

theorem unique105 (h : At limit days x y) (i j : Nat) (k : At limit days i j) :
    x = i ∧ y = j := by
  have a := ((decision105 ..).mpr h).2
  have b := ((decision105 ..).mpr k).2
  simpa using a.symm.trans b

theorem calendar105 :
    At limit days x y ↔ meets limit ∧ 0 < days.getD 5 ∧ days.getD 5 ≤ 30 ∧
      x = 33 ∧ y = 32 + days.getD 5 := by
  have fixed : stable packet now chosen :=
    (BookExamination.robust packet now chosen (inputs limit days).2.2.1).mp rfl
  rw [← decision105,submission,exactDates,and_iff_right fixed]
  unfold interval
  have cal : (F).caseData.calendar = {} := rfl
  rw [cal,BookElectionCourse.openDay]
  rfl

end Obligations.Audit.BookReviewCuts
