import Audit.BookPriorityBranches
namespace Obligations.Audit.BookPriority

open Consistency Composition PartialPerformanceConsistency BookFill

noncomputable def check311 (a : Assessment History Unit) :=
  branch .enrichment a.history.enrichment.specialRuleDisplaces a.history.enrichment.natureExcludesRule

theorem scope311 (a : Assessment History Unit) :
    check311 a = .chosen .obligations ↔ a.history.enrichment.Applies311 :=
  applies _ _ _

theorem narrowed (a : Assessment History Unit) (off : check311 a ≠ .chosen .obligations)
    (x : Outcome) : Witness partialOffer a x ↔ x = .outside311 := by
  have no := mt (scope311 a).mpr off
  constructor
  · intro w
    cases x with
    | outside311 => rfl
    | refusalAllowed | acceptanceRequired => exact (no w.1.1).elim
  rintro rfl
  refine ⟨fun h => no h.1,?_⟩
  rintro (n|n) _ _ ⟨_,h⟩ <;> exact False.elim (no h.1)

/-- В прежней записи outside311 охватывает как неприменимость статьи,
так и отсутствие частичного предложения. Теперь причины различимы. -/
theorem projection (a : Assessment History Unit) (x : Outcome) :
    Witness partialOffer a x ↔ ∃ z, Witness (general partialOffer check311) a z ∧
      z.getD .outside311 = x := by
  constructor
  · intro w
    by_cases h : check311 a = .chosen .obligations
    · exact ⟨some x,(selected _ _ _ _).mpr ⟨h,w⟩,rfl⟩
    exact ⟨none,(displaced _ _ _).mpr h,((narrowed _ h _).mp w).symm⟩
  rintro ⟨_|y,w,rfl⟩
  · exact (narrowed _ ((displaced _ _ _).mp w) _).mpr rfl
  exact ((selected _ _ _ _).mp w).2

variable {Id Party : Type} (p : Surety.ConsecutivePayments Id Party)
  (b : Nat) (c : BookPayments.Contract)

theorem ledger_exact (x : Outcome) :
    (∃ z, Witness (general partialOffer check311) (offer p b c) z ∧ z.getD .outside311 = x)
      ↔ x = verdict p b c := by
  rw [← projection,right]

theorem ledger_unique (z : Option Outcome) :
    Witness (general partialOffer check311) (offer p b c) z ↔
      z = if check311 (offer p b c) = .chosen .obligations then some (verdict p b c) else none := by
  cases z with
  | none => rw [displaced]; split <;> simp_all
  | some x => rw [selected,right]; split <;> simp_all

end Obligations.Audit.BookPriority
