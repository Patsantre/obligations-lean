import Audit.BookReconcileLogEcho
namespace Obligations.Audit.BookReconcileLog
open BookTransferLog
open BookBankGap (actual)
open BookRecoup (Credit)
open Surety (Moment)
open IndependentGuarantee.Variation (byTime)
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem remembered (gap ys seen : List Refund) (a : Refund)
    (old : seen.lookup a.1 = some a.2) :
    collect (gap ++ a::ys) seen = collect (gap ++ ys) seen := by
  induction gap generalizing seen with
  | nil => rw [List.nil_append,step,old];simp
  | cons b gap ih =>
    rw [List.cons_append,List.cons_append,step,step b (gap ++ ys)]
    cases e : seen.lookup b.1 with
    | some v => simp [ih seen old]
    | none =>
      have ne : a.1 ≠ b.1 := by
        intro eq
        rw [eq,e] at old
        cases old
      have keep : (b::seen).lookup a.1 = some a.2 := by
        obtain ⟨k,r⟩ := b
        rw [List.lookup_cons]
        simp only [show (a.1 == k) = false by simp [ne],Bool.false_eq_true,if_false,old]
      exact ih _ keep

theorem laterCopy (as gap bs : List Refund) (a : Refund) (t : Moment) :
    restorationRows (as ++ a::(gap ++ a::bs)) t =
      restorationRows (as ++ a::(gap ++ bs)) t := by
  rw [rows,rows]
  simp only [filtered,filterAppend,List.filter_cons]
  split
  · apply prepend
    intro seen
    rw [step,step a (_ ++ _)]
    cases e : seen.lookup a.1 with
    | some v =>
      by_cases h : v = a.2
      · subst v;simpa using remembered (filtered gap t) (filtered bs t) seen a e
      simp [h]
    | none =>
      apply remembered
      obtain ⟨k,v⟩ := a
      simp
  rfl

end Obligations.Audit.BookReconcileLog
