import Audit.BookEarlyModes
namespace Obligations.Audit.BookEarly
open Consistency Composition

open PerformanceTerm TimingOfSale EarlyPerformanceConsistency

variable (a : Assessment History Unit)
def answer : Outcome :=
  let h := a.history
  ⟨classify h.period h.policy h.offered,
    decide (h.period.last ≤ a.cut.day) && !h.accepted,review h⟩

theorem forced (o : Outcome) (w : Witness early a o) : o = answer a := by
  have t : classify a.history.period a.history.policy a.history.offered = o.timing :=
    w.2 () .timing (.timing _) rfl
  have d : (decide (a.history.period.last ≤ a.cut.day) && !a.history.accepted) = o.stillDue :=
    w.2 () .repeatedDemand (.answer _) rfl
  have r : review a.history = o.reviewRefusal := w.2 () .reviewRefusal (.answer _) rfl
  unfold answer
  dsimp only
  rw [t,d,r]

theorem exact_result (v : early.admissible a) (o : Outcome) :
    Witness early a o ↔ o = answer a := by
  obtain ⟨x,h⟩ := early_realizable a v
  exact ⟨forced a o,fun e => ((forced a x h).trans e.symm) ▸ h⟩

def replacePolicy (p : EarlyPolicy) := {a with history := {a.history with policy := p}}

theorem shared (v : early.admissible a) (p q : EarlyPolicy) :
    (∃ o, Witness early (replacePolicy a p) o ∧ Witness early (replacePolicy a q) o) ↔
      (a.history.period.first ≤ a.history.offered ∨ p.permits = q.permits) := by
  have iff : (a.history.period.first ≤ a.history.offered ∨ p.permits = q.permits) ↔
      classify a.history.period p a.history.offered = classify a.history.period q a.history.offered := by
    have d := not_congr (timing_diff a.history.period a.history.offered p q)
    by_cases h : a.history.offered < a.history.period.first
    · simpa [h,Nat.not_le_of_lt h] using d.symm
    simp [classify,h,Nat.le_of_not_gt h]
  rw [iff]
  constructor
  · rintro ⟨o,h,k⟩
    exact congrArg Outcome.timing ((forced _ _ h).symm.trans (forced _ _ k))
  intro e
  refine ⟨_,(exact_result (replacePolicy a p) v _).mpr rfl,(exact_result (replacePolicy a q) v _).mpr ?_⟩
  simp [answer,replacePolicy,review,e]

theorem accepted (o : Outcome) (h : Witness early a o) (yes : a.history.accepted = true) :
    o.stillDue = false ∧ o.reviewRefusal = false := by
  rw [forced a o h]
  simp [answer,review,yes]

theorem open_question (o : Outcome) (h : Witness early a o) :
    (early.gap a .breachOfGoodFaith ↔ o.reviewRefusal = true) ∧
    (o.reviewRefusal = true ↔ a.history.accepted = false ∧
      a.history.noAdverseConsequences = true ∧ o.timing = .earlyWithoutRight) ∧
    (∀ b, ¬ early.derives a () .breachOfGoodFaith (.answer b)) := by
  rw [forced a o h]
  exact ⟨Iff.rfl,by simp [answer,review,and_assoc],fun _ => id⟩

end Obligations.Audit.BookEarly
