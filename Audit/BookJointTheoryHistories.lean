import Audit.BookJointTheoryActual
import Audit.BookSemanticTests

namespace Obligations.Audit.BookJointTheory
open Consistency BookSemantic BookLocalGlobal BookUnified
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- Each interpretation has its own world and its own admissible outcomes. -/
def byReading (t : Prop) :=
  ∀ (mode : BookCoercion.Reading) (part objected intact yes : Bool)
    (seq : PersonalLiquidationConsistency.Sequence) (d : Int),
    0 ≤ d → d ≤ 30 → ∃ h : tests105 mode part objected intact yes seq d, result t h

theorem readings105 {t : Prop} (proof : t) : byReading t := by
  intro mode part objected intact yes seq d lo hi
  have h := (BookLocalGlobal.range105 mode part objected intact yes seq d).mpr ⟨lo,hi⟩
  exact ⟨h,checked proof h⟩

def supported (t : Prop) (a : Input) (d : Int) :=
  ∃ h : tests105 a.reading a.history.part a.history.objected a.history.intact
    a.history.yes a.history.seq d, result t h

theorem range (t : Prop) (all : byReading t) (a : Input) (d : Int) :
    supported t a d ↔ 0 ≤ d ∧ d ≤ 30 := by
  constructor
  · rintro ⟨h,_⟩
    exact (BookLocalGlobal.range105 ..).mp h
  · rintro ⟨lo,hi⟩
    exact all _ _ _ _ _ _ d lo hi

def solution (t : Prop) (a : Input) (o : Allocation) :=
  realizes a o ∧ supported t a o.delta

theorem preserving (t : Prop) (all : byReading t) (a : Input)
    (o : Allocation) : solution t a o ↔ realizes a o := by
  refine ⟨And.left,fun h => ⟨h,(range t all a o.delta).mpr ?_⟩⟩
  have valid := h.1.1
  exact (BookCoercion.verified_exact ..).mp valid

def openAt (t : Prop) (a : Input) (c : Claim) :=
  ∃ x y, solution t a x ∧ solution t a y ∧ value x c ≠ value y c

theorem gaps (t : Prop) (all : byReading t) (a : Input)
    (c : Claim) : openAt t a c ↔ model.gap a c := by
  simp only [openAt,preserving t all a]
  constructor
  · rintro ⟨x,y,⟨fx,hx⟩,⟨fy,hy⟩,ne⟩
    exact ⟨x,y,fx,fy,fun n k v h => ⟨hx n k v h,hy n k v h⟩,ne⟩
  · rintro ⟨x,y,fx,fy,both,ne⟩
    exact ⟨x,y,⟨fx,fun n k v h => (both n k v h).1⟩,
      ⟨fy,fun n k v h => (both n k v h).2⟩,ne⟩

def histories (t : Prop) :=
  ∀ a : Input, model.admissible a →
    solution t a (witness a.history.rows) ∧
    (∀ o, solution t a o ↔ realizes a o) ∧
    (∀ c, openAt t a c ↔ model.gap a c) ∧
    (∀ n m c x y, applicable a n c x → applicable a m c y → x = y) ∧
    ∀ law : Allocation → Prop,
      (∀ o, solution t a o → law o) → ¬ (∀ o, solution t a o → ¬ law o)

theorem histories105 {t : Prop} (all : byReading t) : histories t := by
  intro a valid
  have real := realization a (BookSemantic.valid _ valid.2.2)
  have sol := (preserving t all a _).mpr real
  refine ⟨sol,preserving t all a,gaps t all a,?_,?_⟩
  · intro n m c x y hx hy
    exact (real.2 n c x hx).symm.trans (real.2 m c y hy)
  · exact fun _ pos neg => neg _ sol (pos _ sol)

def casesChecked (t : Prop) := ∀ mode : BookCoercion.Reading,
  let a := sample mode [firstRecord]
  let b := sample mode [firstRecord,⟨420,30⟩]
  model.admissible a ∧ model.admissible b ∧
  openAt t a (.principal contribution) ∧ ¬ openAt t b (.principal contribution) ∧
  supported t a 0 ∧ supported t a 30 ∧ ¬ supported t a (-1) ∧ ¬ supported t a 31

theorem controls105 {t : Prop} (all : byReading t) : casesChecked t := by
  intro mode
  dsimp only
  rw [gaps t all (sample mode [firstRecord]),gaps t all (sample mode [firstRecord,⟨420,30⟩])]
  simp only [range t all]
  exact ⟨BookSemantic.nonempty _,⟨rfl,rfl,(chronology ⟨0,0⟩ [firstRecord,⟨420,30⟩]).mp (by decide)⟩,
    unresolved _,resolved _,by decide⟩

end Obligations.Audit.BookJointTheory
