import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleDateFile
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

namespace Interleave
open BatchTimeline (Ledger Notices write)
open BatchPayments (Answer)
namespace TimedReplay
namespace Against
namespace Pool
namespace Live
open Subsidiary (Portion)
namespace Split
namespace Round
namespace Agenda
namespace Funds
namespace Flow
namespace Title
namespace Dated
variable (c : Clock)
def insert (x : Row P) : List (Row P) → List (Row P)
  | [] => [x]
  | y :: ys => if (c (tag x)).before (c (tag y)) then x :: y :: ys else y :: insert x ys

def sort : List (Row P) → List (Row P)
  | [] => []
  | x :: xs => insert c x (sort xs)

def rows (f : CaseFile P) := f.base.actions.map Row.act ++ f.sales.map Row.sale

def ordered : List (Row P) → Bool
  | [] => true
  | x :: xs => xs.all (fun y => (c (tag x)).before (c (tag y))) && ordered xs

def respects (r : Relation) : List (Row P) → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, r (tag x,tag y) = true) ∧ respects r xs

theorem weight (m : Row P → Nat) (xs : List (Row P)) :
    BatchPayments.sum m (sort c xs) = BatchPayments.sum m xs := by
  have ins (x : Row P) (ys : List (Row P)) :
      BatchPayments.sum m (insert c x ys) = m x + BatchPayments.sum m ys := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [insert]; split <;> simp only [BatchPayments.sum,ih] <;> omega
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [sort,ins,ih]; rfl

theorem member (x : Row P) (xs : List (Row P)) : x ∈ sort c xs ↔ x ∈ xs := by
  have ins (y : Row P) (ys : List (Row P)) : x ∈ insert c y ys ↔ x = y ∨ x ∈ ys := by
    induction ys with
    | nil => simp [insert]
    | cons z zs ih =>
      rw [insert]; split <;> simp only [List.mem_cons,ih,or_left_comm]
  induction xs with
  | nil => rfl
  | cons y ys ih => simp only [sort,ins,ih,List.mem_cons]

theorem exactOrder (f : CaseFile P) {r : Relation} (hr : chronological r) :
    let d := stamp (keys f) r
    ordered d (sort d (rows f)) = true ↔ respects r (sort d (rows f)) := by
  let d := stamp (keys f) r
  suffices ∀ xs : List (Row P), (∀ x ∈ xs, tag x ∈ keys f) →
      (ordered d xs = true ↔ respects r xs) by
    apply this
    intro x h
    have m := (member d x (rows f)).mp h
    have union (xs ys : List (Row P)) : x ∈ xs ++ ys → x ∈ xs ∨ x ∈ ys := by
      induction xs with
      | nil => exact Or.inr
      | cons a xs ih =>
        simp only [List.cons_append,List.mem_cons]
        exact fun k => k.elim (fun e => .inl (.inl e)) (fun e => (ih e).imp_left Or.inr)
    unfold rows at m
    have m := union _ _ m
    simp only [List.mem_map] at m
    rcases m with ⟨i,e,rfl⟩|⟨s,e,rfl⟩
    · exact List.mem_append_of_mem_left _ (List.mem_append_of_mem_left _ (List.mem_map_of_mem Flow.tag e))
    exact List.mem_append_of_mem_right _ (List.mem_append_of_mem_left _ (List.mem_map_of_mem (fun s => tag (.sale s)) e))
  intro xs h
  induction xs with
  | nil => simp [ordered,respects]
  | cons x xs ih =>
    have sub : ∀ y ∈ xs, tag y ∈ keys f := fun y m => h y (.tail _ m)
    have eq (y : Row P) (m : y ∈ xs) :=
      reflects hr (keys f) _ _ (h x (.head _)) (sub y m)
    simp only [ordered,respects,Bool.and_eq_true,List.all_eq_true,ih sub]
    exact and_congr (forall_congr' fun y => forall_congr' fun m => by rw [show d = _ from rfl,eq y m]) Iff.rfl
end Dated
end Title
end Flow
end Funds
end Agenda
end Round
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
