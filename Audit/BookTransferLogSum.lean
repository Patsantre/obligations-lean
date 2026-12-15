import Audit.BookRecoupWitness
namespace Obligations.Audit.BookTransferLog
open BookBeneficiary
open BookExpenseLink (recourse evidence)
open BookUnified (burden contribution ledger105)
open BookBankGap (actual)
open BookAuthorArchive (Journal Queries asks)
open BookCoercion (Reading)
open IndependentGuarantee.BeneficiaryLiability (Causation)
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000
open Surety (Moment)
open BookRecoup (Credit)
open IndependentGuarantee.Variation (Reimbursement)
open IndependentGuarantee.BeneficiaryLiability (Restoration)

variable {A : Type} [DecidableEq A]
def total (f : A → Nat) : List A → Nat
  | [] => 0
  | x::xs => if x ∈ xs then total f xs else f x + total f xs

theorem ext (xs : List A) (f g : A → Nat) (eq : ∀ a ∈ xs, f a = g a) :
    total f xs = total g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [total,total,ih (fun x m => eq x (.tail _ m)),eq a (.head _)]

theorem zero (xs : List A) (f : A → Nat) (h : ∀ a ∈ xs, f a = 0) : total f xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [total,ih (fun x m => h x (.tail _ m)),h _ (.head _)]
    simp

def skip (a : A) (f : A → Nat) := fun x => if x = a then 0 else f x

theorem split (xs : List A) (f : A → Nat) (a : A) (h : a ∈ xs) :
    total f xs = f a + total (skip a f) xs := by
  induction xs with
  | nil => cases h
  | cons b xs ih =>
    rw [total,total]
    by_cases m : a ∈ xs
    · have eq := ih m
      by_cases same : b = a
      · subst b; simp only [if_pos m,eq]
      have k : skip a f b = f b := if_neg same
      rw [k,eq]
      split <;> omega
    have same := (List.mem_cons.mp h).resolve_right m
    subst b
    have e : total (skip a f) xs = total f xs :=
      ext xs _ _ (fun x hx => if_neg (fun eq : x = a => m (eq ▸ hx)))
    simp [e,skip,m]

theorem invariant (xs ys : List A) (f : A → Nat)
    (h : ∀ a, f a ≠ 0 → (a ∈ xs ↔ a ∈ ys)) : total f xs = total f ys := by
  induction xs generalizing f with
  | nil =>
    exact (zero ys f (fun a m => by
      by_cases e : f a = 0
      · exact e
      cases (h a e).mpr m)).symm
  | cons a xs ih =>
    by_cases m : a ∈ xs
    · rw [total,if_pos m]
      apply ih
      intro b hb
      rw [← h b hb,List.mem_cons]
      exact ⟨Or.inr,fun v => v.elim (fun eq => eq.symm ▸ m) id⟩
    rw [total,if_neg m]
    by_cases z : f a = 0
    · rw [z,Nat.zero_add]
      apply ih
      intro b hb
      rw [← h b hb,List.mem_cons]
      exact ⟨Or.inr,fun t => t.resolve_left (by intro eq; subst b; exact hb z)⟩
    rw [split ys f a ((h a z).mp (.head _))]
    have same : total f xs = total (skip a f) xs :=
      ext xs _ _ (fun x hx => (if_neg (fun eq : x = a => m (eq ▸ hx))).symm)
    rw [same]
    apply congrArg (f a + ·)
    apply ih
    intro b hb
    by_cases eq : b = a
    · simp [skip,eq] at hb
    simp only [skip,if_neg eq] at hb
    rw [← h b hb,List.mem_cons,or_iff_right eq]

end Obligations.Audit.BookTransferLog
