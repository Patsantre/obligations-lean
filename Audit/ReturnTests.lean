import Audit.ReturnExposure
import Audit.PacketExposureTests

namespace Obligations.Audit.ReturnTests
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister

def lines : List (RecoveryLine Bool) := [⟨⟨1,0⟩,false,5,5⟩,⟨⟨2,0⟩,true,5,5⟩]
def early : Row Bool := ⟨⟨3,0⟩,.principal,none,5⟩
def later : Row Bool := ⟨⟨3,1⟩,.surety,some false,5⟩
def book := [later,early]

example : review lines book = true := by decide
example : cap lines book early.atTime false = 0 := by decide
example : used (allocate lines.reverse book) early.atTime true = 5 := by decide
example : used (allocate lines book) early.atTime true = 5 := by decide
example : review lines [{early with amount := 6},later] = false := by decide
example : review lines [{early with atTime := ⟨0,0⟩}] = false := by decide
example : review lines [{later with amount := 6}] = false := by decide
example : review [] [later] = false := by decide
example : review lines [{later with demand := none},early] = true := by decide
example : review lines [{early with amount := 7}] = true := by decide
example : review lines [{early with amount := 0}] = true := by decide
example : review [⟨⟨3,2⟩,false,5,5⟩] [later] = false := by decide
example : review (⟨⟨3,1⟩,false,5,5⟩ :: lines) [{early with amount := 10},later] = true := by decide

theorem forced (ps : List (Posting Bool)) (h : Legal lines book ps) :
    used ps early.atTime true = 5 := by
  have l := h.2 later.atTime false
  change 5 + used ps later.atTime false ≤ 5 at l
  have m := used_mono ps early.atTime later.atTime (by decide) false
  have b := balanced _ ps early.atTime (fun p mem => (h.1.2 p mem).1)
  rw [h.1.1] at b
  change used ps early.atTime true + (used ps early.atTime false + 0) = 5 at b
  omega

def choice (i : Bool) : List (Posting Bool) := [⟨early,fun k => if k = i then 5 else 0⟩]

theorem ambiguous (i : Bool) : Legal lines [early] (choice i) := by
  refine ⟨⟨rfl,?_⟩,?_⟩
  · intro p m
    simp [choice] at m
    subst p
    constructor
    · cases i <;> rfl
    · intro k miss
      cases k <;> exact False.elim (miss (by decide))
  · intro t k
    cases e : t.before early.atTime with
    | true =>
      simp [direct,tally,choice,used,e,early] at *
    | false =>
      have a : t.before ⟨1,0⟩ = false := DatedObservations.le_trans (b := early.atTime) (by decide) e
      have b : t.before ⟨2,0⟩ = false := DatedObservations.le_trans (b := early.atTime) (by decide) e
      cases i <;> cases k <;> simp [direct,tally,choice,used,gross,lines,a,b,e,early] at * <;> omega

example : used (choice true) early.atTime true ≠ used (choice false) early.atTime true := by decide

example (b : Bool) :
    let tr := PacketExposureTests.trace b
    review tr.result.outlays tr.credits = true := by cases b <;> rfl

end Obligations.Audit.ReturnTests
