import Audit.BookBalanceCutsFile
namespace Obligations.Audit.BookBalanceCuts
open Damages BookLossCuts CourtInterestSettlement
open Surety (Moment)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option quotPrecheck false

open CoverDamageExamples (endWork)
def rule : StatutoryMeasure String := ⟨"предел",false,some 3000⟩
def condition : CapClause String :=
  {BookCeiling.clause 500 (some false) with adhesion := BookCeiling.fact true}
def terms : LimitTerms String String := ⟨endWork.ref,some rule,some condition⟩
def reduced (n : Nat) := terms.bound .full n (day 26) (day 30)

theorem protection : terms.clauseStatus (day 26) (day 30) = .void400 :=
  protectedAdvanceClause endWork.ref rule condition _ _ rfl rfl rfl rfl

theorem bound (n : Nat) : reduced n = .ok (min n 3000) := by
  have h : terms.clauseStatus (day 26) (day 30) none = .void400 := protection
  unfold reduced LimitTerms.bound
  simp only [show terms.clause = some condition from rfl,h]
  rfl

theorem balanceRange (i n a b left : Nat) :
    (∃ o, o ≤ min a b ∧ BookSecondary.remainder (rest i n).total a b o = left) ↔
      500+max i 150-n-(a+b) ≤ left ∧ left ≤ 500+max i 150-n-max a b := by
  rw [BookSecondary.overlap,(cleared i n).2.1]

theorem overlapValue (i n a b left o : Nat)
    (positive : 0 < left) (valid : o ≤ min a b)
    (same : BookSecondary.remainder (rest i n).total a b o = left) :
    o + (500 + max i 150) = left + n + a + b := by
  unfold BookSecondary.remainder at same
  rw [(cleared i n).2.1] at same
  omega

theorem extra (n returned : Nat) :
    (BookRepair.run 100 80 n returned false).toOption =
      (BookRepair.run 100 80 n returned true).toOption.map
        (fun pooled => pooled + min n (returned-80)) := by
  rw [BookRepair.actual,BookRepair.combined,BookRepair.gap _ _ _ _ (by decide)]
  rfl

end Obligations.Audit.BookBalanceCuts
