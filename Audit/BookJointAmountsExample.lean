import Audit.BookJointAmountsCompute
namespace Obligations.Audit.BookJointAmounts
open BookJointChoice
variable {E J V : Type} [DecidableEq E]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open ParagraphFields
variable {X : Type}
open BookFill.Identity BookReadings BookChronology SuretyConsistency
variable {Id P : Type} [DecidableEq Id] [DecidableEq P] {profile : Profile}
  (d : Case Id P profile)
local notation "History" => Lawsuits Id P
open BookFill.ChargeTests BookSuretyPayment
variable (n : Int) (hn : 0 ≤ n ∧ n ≤ 30)
local notation "Small" => instanceAtDate n hn false

inductive Source where | first | second | third deriving DecidableEq

def history : Source → BookGround.ListOfClaims
  | .first => BookGround.one
  | .second => BookGround.two
  | .third => BookGround.three

def requirements (floor cap trigger : Nat) : Source → Nat → List (Content Action)
  | .first,v => if v ≤ cap then left else []
  | .second,v => if floor ≤ v then pending else []
  | .third,v => if v < trigger then right else [warningAt 9]

theorem triple105 (floor cap trigger : Nat) :
    joint Small history (requirements floor cap trigger) ↔
      max 400 (max floor trigger) ≤ min 500 cap := by
  constructor
  · rintro ⟨m,ok,z,h⟩
    have a := h .first
    have b := h .second
    have c := h .third
    obtain ⟨u,v⟩ := BookGround.tied n hn m ok
    simp only [history,requirements,← u,← v] at a b c
    have upper : m BookGround.one ≤ cap := by
      apply Classical.byContradiction
      intro bad
      simp [bad,covers] at a
    have lower : floor ≤ m BookGround.one := by
      apply Classical.byContradiction
      intro bad
      simp [bad,covers] at b
    have ready : trigger ≤ m BookGround.one := by
      by_cases e : m BookGround.one < trigger
      · rw [if_pos e] at c
        rw [if_pos upper] at a
        rw [if_pos lower] at b
        exact False.elim (BookJointChoice.triple.2.2.2 ⟨z,by simp [a,b,c]⟩)
      omega
    have range := ((printed _ _).mp ok).1 BookGround.one
    rw [values_exact] at range
    change 400 ≤ m BookGround.one ∧ m BookGround.one ≤ 500 at range
    omega
  intro h
  let v := max 400 (max floor trigger)
  have lo : floor ≤ v := by dsimp [v]; omega
  have hi : v ≤ cap := by dsimp [v]; omega
  have hit : ¬v < trigger := by dsimp [v]; omega
  obtain ⟨m,ok,a,b,c⟩ := BookGround.realize n hn v (by dsimp [v]; omega) (by dsimp [v]; omega)
  refine ⟨m,ok,fun e => e.deal ≠ 8,?_⟩
  intro j
  cases j <;> simp only [history,requirements,a,b,c,if_pos lo,if_pos hi,if_neg hit]
  · exact ⟨_,.head _,show 7 ≠ 8 by decide⟩
  · exact ⟨silenceAt 8,by decide,show ¬(8 ≠ 8) from fun e => e rfl⟩
  exact ⟨_,.head _,show 9 ≠ 8 by decide⟩

end Obligations.Audit.BookJointAmounts
