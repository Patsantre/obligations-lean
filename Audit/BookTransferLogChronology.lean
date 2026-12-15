import Audit.BookTransferLogDates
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

theorem increasing (xs : List Row) (u v : Moment) (le : through u v) :
    BookRecoup.follows (state xs u) (state xs v) := by
  have bound (k : Credit → Nat) : total (weight u k) xs ≤ total (weight v k) xs := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons a xs ih =>
      have h : weight u k a ≤ weight v k a := by
        unfold weight
        split
        · next on =>
          rw [if_pos (And.intro on.1 (trans on.2 le))]
          exact Nat.le_refl _
        exact Nat.zero_le _
      rw [total,total]
      split
      · exact ih
      exact Nat.add_le_add h ih
  exact ⟨bound _,bound _,bound _,bound _⟩

theorem chronology (xs : List Row) :
    BookRecoup.inOrder BookRecoup.start (timeline xs) = true := by
  have walk (ts : List Moment) (prev : Credit) (h : ordered ts)
      (hi : ∀ t ∈ ts, through t actual.cut)
      (lo : ∀ t ∈ actual.cut::ts, BookRecoup.follows prev (state xs t)) :
      BookRecoup.inOrder prev (ts.map (state xs) ++ [state xs actual.cut]) = true := by
    induction ts generalizing prev with
    | nil =>
      have first := lo _ (.head _)
      exact (Bool.and_eq_true ..).mpr ⟨decide_eq_true first,rfl⟩
    | cons a ts ih =>
      have first := lo _ (.tail _ (.head _))
      simp only [List.map,List.cons_append,BookRecoup.inOrder,Bool.and_eq_true]
      refine ⟨decide_eq_true first,ih _ h.2 (fun t m => hi t (.tail _ m)) ?_⟩
      intro t m
      apply increasing
      rcases List.mem_cons.mp m with rfl|m
      · exact hi a (.head _)
      exact h.1 _ m
  refine walk _ _ (order _) ?_ (fun _ _ => ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩)
  intro t m
  obtain ⟨r,_,ok,rfl⟩ := (marked xs t).mp m
  exact (of_decide_eq_true ok).1

theorem terminal (xs : List Row) :
    BookRecoup.last BookRecoup.start (timeline xs) = state xs actual.cut := by
  unfold timeline
  generalize (marks xs).map (state xs) = ys
  generalize BookRecoup.start = a
  induction ys generalizing a with
  | nil => rfl
  | cons y _ ih => exact ih y

end Obligations.Audit.BookTransferLog
