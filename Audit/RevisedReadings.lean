import Audit.RevisedRegistry

namespace Obligations.Audit.RevisedReadings
open Consistency Composition RevisedBalances SettlementPaths SettlementSeries
open SettlementReadings (under translate atMinimum)
open PaymentKnowledge (Archive inside)
open Penalty (MinimumUnitReading)

variable {I : Type} [DecidableEq I] (rs : I → Date → BasisRecord) (choose : Policy I)
  (s t : MinimumUnitReading) (old : List Receipt) (xs : Archive I) (a : Date)

def seen (i : I) (p : Date) := under s (rs i p)
def convert (i : I) (r : BasisRecord) := translate t r (choose i (under s r))

theorem replace (r : BasisRecord) : under s (under t r) = under s r := by
  cases r <;> rfl

theorem translate_eq (r : BasisRecord) (v : Option Nat) :
    translate t (under s r) v = translate t r v := by
  simp only [translate,atMinimum,replace]

theorem sameDomain : ready old xs (seen rs s) a ↔ ready old xs (seen rs t) a := by
  have eq (i : I) (p : Date) :
      Valid (SettlementReview.basis (seen rs s i p)) p ↔
        Valid (SettlementReview.basis (seen rs t i p)) p := by
    rw [← SettlementReview.eligible_iff,← SettlementReview.eligible_iff,seen,seen,
      SettlementReadings.sameFacts _ _ s t]
  simp only [ready,eq]

theorem switched (yes : permitted (seen rs s) choose a) :
    permitted (seen rs t) (convert choose s t) a ∧
    ∀ i p, inside a p →
      debt (seen rs s) (convert (convert choose s t) t s) i p = debt (seen rs s) choose i p := by
  constructor
  · intro i p h
    have q := (SettlementReadings.transfer (rs i p) s t _ (yes i p h)).1
    simpa only [debt,seen,convert,translate_eq,replace] using q
  intro i p h
  have q := (SettlementReadings.transfer (rs i p) s t _ (yes i p h)).2
  simpa only [debt,seen,convert,translate_eq,replace] using q

theorem transfer (ok : ready old xs (seen rs s) a)
    (out : Outputs xs (seen rs s) choose)
    (w : Witness (model old xs (seen rs s) choose) a out) :
    ∃ next, Witness (model old xs (seen rs t) (convert choose s t)) a next ∧
      ∀ i p, inside a p → atMinimum (rs i p) ≠ true → (next i p).1 = (out i p).1 := by
  have yes := (RevisedBalances.exact _ _ _ _ _ ok).mp ⟨out,w⟩
  have target := (sameDomain rs s t old xs a).mp ok
  obtain ⟨next,h⟩ := (RevisedBalances.exact _ _ _ _ _ target).mpr (switched rs choose s t a yes).1
  refine ⟨next,h,?_⟩
  intro i p past other
  rw [determined _ _ _ _ _ _ h i p past,determined _ _ _ _ _ _ w i p past]
  simp only [debt,seen,convert,translate_eq,replace]
  simp only [translate,if_neg other]

end Obligations.Audit.RevisedReadings
