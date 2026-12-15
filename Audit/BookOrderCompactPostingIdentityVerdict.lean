import Audit.BookOrderCompactPostingIdentitySearch
namespace Obligations.Audit.FiniteConsistency
open BookFill BookFill.Sales BookFill.Sales.Timed BookFill.Sales.Timed.OrderAudit
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open FromForm FromForm.Common FromForm.Common.Union.Calendar
open FromForm.Common.Union.Calendar.Court FromForm.Common.Union.Calendar.Court.Recovered

variable {P B J Q : Type} [DecidableEq P] [DecidableEq B]
open Surety (Moment)
open Subsidiary (Portion)
open PortionPartitionConsistency
namespace History
namespace Posting
open Refunds
namespace IdentityCheck

inductive Verdict (I : Type) where
  | none
  | unique (f : I → String)
  | ambiguous (f g : I → String)

variable {I : Type} (is : List I)
def same (f g : I → String) := is.all fun i => f i == g i

def decideLinks : List (I → String) → Verdict I
  | [] => .none
  | f :: fs =>
    match fs.find? (fun g => !same is f g) with
    | none => .unique f
    | some g => .ambiguous f g

def describes (p : (I → String) → Prop) : Verdict I → Prop
  | .none => ∀ f, ¬p f
  | .unique f => p f ∧ ∀ g, p g → g = f
  | .ambiguous f g => p f ∧ p g ∧ f ≠ g

theorem same_iff (cover : ∀ i, i ∈ is) (f g : I → String) :
    same is f g = true ↔ f = g := by
  simp only [same,List.all_eq_true,beq_iff_eq]
  exact ⟨fun h => funext (fun i => h i (cover i)),by rintro rfl; simp⟩

theorem alternative (cover : ∀ i, i ∈ is) (f : I → String) (fs : List (I → String)) :
    match fs.find? (fun g => !same is f g) with
    | none => ∀ g ∈ fs, g = f
    | some g => g ∈ fs ∧ f ≠ g := by
  induction fs with
  | nil => simp [List.find?]
  | cons g gs ih =>
    by_cases h : same is f g = true
    · have eq := (same_iff _ cover _ _).mp h
      simp only [List.find?,h,Bool.not_true,Bool.false_eq_true,if_false]
      cases e : gs.find? (fun g => !same is f g) with
      | none =>
        rw [e] at ih
        exact List.forall_mem_cons.mpr ⟨eq.symm,ih⟩
      | some x =>
        rw [e] at ih
        exact ⟨.tail _ ih.1,ih.2⟩
    have ne := mt (same_iff is cover f g).mpr h
    simp [List.find?,Bool.eq_false_iff.mpr h,ne]

theorem verdict_exact (cover : ∀ i, i ∈ is) (fs : List (I → String)) :
    describes (fun f => f ∈ fs) (decideLinks is fs) := by
  cases fs with
  | nil => simp [decideLinks,describes]
  | cons f fs =>
    have h := alternative is cover f fs
    simp only [decideLinks]
    cases e : fs.find? (fun g => !same is f g) with
    | none =>
      rw [e] at h
      exact ⟨List.Mem.head _,List.forall_mem_cons.mpr ⟨rfl,h⟩⟩
    | some g =>
      rw [e] at h
      exact ⟨List.Mem.head _,List.Mem.tail _ h.1,h.2⟩

end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
