import Audit.BookReconcileLogJoint
namespace Obligations.Audit.BookReconcileLog
open BookTransferLog
open BookBankGap (actual)
open BookRecoup (Credit)
open Surety (Moment)
open IndependentGuarantee.Variation (byTime)
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem twice (a : Refund) (ys seen : List Refund) :
    collect (a::a::ys) seen = collect (a::ys) seen := by
  rw [step]
  cases e : seen.lookup a.1 with
  | none =>
    obtain ⟨k,v⟩ := a
    simp only [step,e,List.lookup_cons,beq_self_eq_true,if_true]
  | some v =>
    by_cases s : v = a.2
    · subst v; simp
    · rw [step]; simp [e,s]

theorem prepend (as bs cs : List Refund)
    (h : ∀ seen, collect bs seen = collect cs seen) (seen : List Refund) :
    collect (as ++ bs) seen = collect (as ++ cs) seen := by
  induction as generalizing seen with
  | nil => exact h seen
  | cons a as ih =>
    rw [List.cons_append,List.cons_append,step,step a (as ++ cs)]
    cases seen.lookup a.1 <;> simp [ih]

theorem filterAppend (as bs : List Refund) (f : Refund → Bool) :
    (as ++ bs).filter f = as.filter f ++ bs.filter f := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [List.filter_cons,ih];split <;> rfl

theorem duplicate (as bs : List Refund) (a : Refund) (t : Moment) :
    restorationRows (as ++ a::a::bs) t = restorationRows (as ++ a::bs) t := by
  rw [rows,rows]
  simp only [filtered,filterAppend,List.filter_cons]
  split
  · exact prepend _ _ _ (twice _ _) _
  rfl

theorem invisible (as bs : List Refund) (a : Refund) (t : Moment)
    (no : ¬ (through a.2.atTime t ∧ 0 < a.2.amount)) :
    restorationRows (as ++ a::bs) t = restorationRows (as ++ bs) t := by
  rw [rows,rows]
  simp [filtered,filterAppend,List.filter_cons,byTime,through] at no ⊢
  split
  · rename_i h
    exact False.elim ((Nat.not_lt_of_ge (Nat.le_of_eq (no h.1))) h.2)
  rfl

end Obligations.Audit.BookReconcileLog
