import Audit.CessionReplay
namespace Obligations.Audit.Cession
open AssignedSetoff (Reading)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Невручение и недоказанность различаются. Значимое для суммы неизвестное
появляется ровно при совокупности пяти условий из журнала. -/
theorem applied_open (a : Input) (h : Admissible a) :
    model.gap a .applied ↔ visible a = none ∧ a.history.sender ≠ .other ∧
      inTime a.history a.reading = false ∧ permitted a.history = true ∧ 0 < a.history.cap := by
  have positive := h.positive
  have active := h.active
  change (result a false).applied ≠ (result a true).applied ↔ _
  cases e : visible a with
  | some b => simp [result,limits,received,e]
  | none =>
    simp only [result,settle,limits,eligibleUnits,received,e,Option.getD,boundary,grant]
    by_cases sender : a.history.sender = .other
    · simp [sender]
    cases t : inTime a.history a.reading <;> cases g : permitted a.history <;>
      simp [sender,t,g,room,Setoff.availableAmount,Setoff.portionUnits,Option.elim] <;> omega

theorem related_gaps (a : Input) (h : Admissible a) :
    ¬ model.gap a .conditions ∧ ¬ model.gap a .transferred ∧ ¬ model.gap a .old ∧
    (model.gap a .new ↔ model.gap a .applied) ∧
    (model.gap a .active ↔ model.gap a .applied) := by
  have l := realizes a h false
  have r := realizes a h true
  have transfer : (result a false).transferred = (result a true).transferred := rfl
  have p := l.passive
  have q := r.passive
  have u := l.active
  have v := r.active
  refine ⟨fun e => e rfl,fun e => e rfl,fun e => e rfl,?_,?_⟩ <;>
    simp only [model,Open,value] <;> omega

theorem same_amount (a : Input) (w v : Bool) :
    (result a w).applied = (result a v).applied ↔ result a w = result a v := by
  constructor
  · intro eq
    simp only [result,settle,limits] at eq ⊢
    rw [eq]
  · exact fun e => congrArg Totals.applied e

/-- Явный вывод по сумме двумя разными способами при каждом закрытом вопросе. -/
theorem two_derivations (a : Input) (h : Admissible a) (closed : ¬ model.gap a .applied) :
    model.derives a .available .applied (result a false).applied ∧
    model.derives a .maximum .applied (result a false).applied := by
  have same (w : Bool) : (result a false).applied = (result a w).applied := by
    cases w
    · rfl
    · exact Classical.byContradiction closed
  constructor
  · intro w
    rw [same w]
    exact ⟨_,limits_total a h w,.available⟩
  · intro w
    rw [same w]
    exact ⟨_,limits_total a h w,.maximum _ (realizes a h w).maximal⟩

end Obligations.Audit.Cession
