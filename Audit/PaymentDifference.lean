import Audit.BalanceHistory
import Audit.RegistryEvidenceProof

namespace Obligations.Audit.PaymentKnowledge
open Consistency Composition DocumentArchive BalanceHistory SettlementPaths SettlementSeries
open SettlementDocuments (Separate)
open Surety (Moment)
open DatedObservations (le_trans)
variable {I : Type} [DecidableEq I]

def remove (x : Line I) (ys : File I) := ys.filter fun p => decide (p ≠ x)

def difference : File I → File I → File I
  | [],ys => ys
  | x :: xs,ys => difference xs (remove x ys)

theorem removed (p x : Line I) (ys : File I) :
    p ∈ remove x ys ↔ p ∈ ys ∧ p ≠ x := by
  simp only [remove,List.mem_filter,decide_eq_true_eq]

theorem fresh (xs ys : File I) (p : Line I) :
    p ∈ difference xs ys ↔ p ∈ ys ∧ p ∉ xs := by
  induction xs generalizing ys with
  | nil => simp [difference]
  | cons x xs ih => simp only [difference,ih,removed,List.mem_cons,not_or,and_assoc,ne_eq]

theorem absent (x : Line I) (xs : File I) (h : Separate (receipts (x :: xs))) :
    x ∉ xs := fun m => h.1 _ (List.mem_map.mpr ⟨x,m,rfl⟩) rfl

theorem untouched (x : Line I) (xs : File I) (no : x ∉ xs) : remove x xs = xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨ne,tail⟩ := not_or.mp (fun h => no (List.mem_cons.mpr h))
    have same := ih tail
    unfold remove at *
    simp only [List.filter,decide_eq_true (Ne.symm ne),same]

theorem clean (x : Line I) (ys : File I) (h : Separate (receipts ys)) :
    Separate (receipts (remove x ys)) := by
  induction ys with
  | nil => trivial
  | cons y ys ih =>
    have tail := ih h.2
    change Separate (receipts (List.filter _ (y :: ys)))
    rw [List.filter]
    split
    · refine ⟨?_,tail⟩
      intro r m
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
      exact h.1 _ (List.mem_map.mpr ⟨z,(List.mem_filter.mp hz).1,rfl⟩)
    exact tail

theorem take (x : Line I) (ys : File I) (i : I) (m : x ∈ ys)
    (h : Separate (receipts ys)) :
    (if x.claim.purpose = i then x.receipt.cash else 0) + amount (remove x ys) i =
      amount ys i := by
  induction ys with
  | nil => contradiction
  | cons y ys ih =>
    by_cases e : y = x
    · subst y
      have u := untouched x ys (absent x ys h)
      have eq : remove x (x :: ys) = ys := by
        unfold remove at *
        rw [List.filter,u]; simp
      rw [eq]
      rfl
    have tail := ih ((List.mem_cons.mp m).resolve_left (Ne.symm e)) h.2
    have eq : remove x (y :: ys) = y :: remove x ys := by
      simp only [remove,List.filter,decide_eq_true e]
    rw [eq]
    unfold amount at *
    rw [amount.MultipleSum,amount.MultipleSum]
    omega

theorem split (xs ys : File I) (i : I) (a : Separate (receipts xs))
    (b : Separate (receipts ys)) (sub : ∀ p ∈ xs, p ∈ ys) :
    amount xs i + amount (difference xs ys) i = amount ys i := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_add _
  | cons x xs ih =>
    have rest : ∀ p ∈ xs, p ∈ remove x ys := by
      intro p m
      exact (removed ..).mpr ⟨sub p (.tail _ m),fun eq => absent x xs a (eq ▸ m)⟩
    have sum := ih (remove x ys) a.2 (clean x ys b) rest
    have first := take x ys i (sub x (.head _)) b
    rw [difference,← first,← sum,← Nat.add_assoc]
    rfl

end Obligations.Audit.PaymentKnowledge
