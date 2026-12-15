import Audit.BookPrioritySheetBasis
namespace Obligations.Audit.BookPrioritySheet
open Consistency Composition BookPriority
open AccordDischargeConsistency (Stage Reading model)
abbrev Positions := Stage → Accord.OriginalPosition

def timeline (r : Reading) (part : Bool) : Positions
  | .beforeReceipt =>
    let n := match r with | .sarbash => 3 | .deferred => if part then 1 else 0
    ⟨3,n,n⟩
  | .receipt =>
    let n := if part then 1 else 0
    ⟨n,n,n⟩

theorem shape (r : Reading) (part : Bool) (p : Positions)
    (h : Witness model (BookExit.template r part) p) : p = timeline r part := by
  funext s
  cases r <;> cases part <;> cases s <;> exact h.1 _

variable (l : Limits) (r : Reading) (part : Bool)
def result := if appliesAccord l then some (timeline r part) else none

def valid (z : Option Positions) :=
  Witness (general model (fun _ => rule l)) (BookExit.template r part) z

theorem unique (z : Option Positions) (h : valid l r part z) : z = result l r part := by
  unfold result
  cases z with
  | none =>
    have off : rule l ≠ .chosen .obligations := (displaced ..).mp h
    rw [if_neg (mt (accordScope l).mpr off)]
  | some p =>
    have on : rule l = .chosen .obligations ∧ Witness model (BookExit.template r part) p :=
      (selected ..).mp h
    rw [if_pos ((accordScope l).mp on.1),shape r part p on.2]

theorem accordExact (z : Option Positions) : valid l r part z ↔ z = result l r part := by
  refine ⟨unique l r part z,?_⟩
  rintro rfl
  have joint : JointlyRealizable (general model (fun _ => rule l)) := accord_joint _ _ _ _
  obtain ⟨p,h⟩ := joint (BookExit.template r part) (fun _ => ⟨rfl,rfl⟩)
  rw [← unique l r part p h]
  exact h

theorem readings : result l .sarbash part = result l .deferred part ↔ appliesAccord l = false := by
  unfold result
  cases appliesAccord l with
  | false => simp
  | true =>
    simp only [if_true,Option.some.injEq]
    constructor
    · intro e
      have eq := congrFun e .beforeReceipt
      cases part <;> cases eq
    intro e
    cases e

end Obligations.Audit.BookPrioritySheet
