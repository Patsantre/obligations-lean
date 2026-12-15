import Audit.BookOrderCompactPostingCorrection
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

variable (id : String) (cut : Moment)
def eligible (x : Adjustment) := x.id = id ∧ cut.before x.cut = false

def latest : List Adjustment → Option Adjustment
  | [] => none
  | x :: xs =>
    let k := latest xs
    if x.id == id && !cut.before x.cut then
      match k with
      | none => some x
      | some y => if x.cut.before y.cut then some y else some x
    else k

def best (xs : List Adjustment) : Option Adjustment → Prop
  | none => ∀ x ∈ xs, ¬ eligible id cut x
  | some y => y ∈ xs ∧ eligible id cut y ∧
      ∀ x ∈ xs, eligible id cut x → y.cut.before x.cut = false

theorem latest_best (xs : List Adjustment) : best id cut xs (latest id cut xs) := by
  induction xs with
  | nil => simp [latest,best]
  | cons x xs ih =>
    rw [latest]
    by_cases h : eligible id cut x
    · have good : (x.id == id && !cut.before x.cut) = true := by simp [h.1,h.2]
      simp only [good,if_true]
      cases e : latest id cut xs with
      | none =>
        rw [e] at ih
        exact ⟨.head _,h,by rw [List.forall_mem_cons]; exact
          ⟨fun _ => noLater _,fun y m k => False.elim (ih y m k)⟩⟩
      | some y =>
        rw [e] at ih
        obtain ⟨m,k,v⟩ := ih
        by_cases f : x.cut.before y.cut = true
        · simp only [f,if_true,best,List.forall_mem_cons]
          exact ⟨.tail _ m,k,fun _ => by simp [Surety.Moment.before] at *; omega,v⟩
        simp only [f,if_false,best,List.forall_mem_cons]
        exact ⟨.head _,h,fun _ => noLater _,fun z a b =>
          transTime (v z a b) (Bool.eq_false_iff.mpr f)⟩
    have bad : (x.id == id && !cut.before x.cut) = false := by
      simp [eligible] at h
      simp
      exact h
    simp only [bad,Bool.false_eq_true,if_false]
    cases e : latest id cut xs with
    | none => rw [e] at ih; exact List.forall_mem_cons.mpr ⟨h,ih⟩
    | some y =>
      rw [e] at ih
      exact ⟨.tail _ ih.1,ih.2.1,List.forall_mem_cons.mpr
        ⟨fun f => False.elim (h f),ih.2.2⟩⟩

end Posting
end History
end Obligations.Audit.FiniteConsistency
