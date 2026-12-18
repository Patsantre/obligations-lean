import Audit.JointFive.DispatchLaws
namespace Obligations.Audit.JointFive.Clock
open IndependentGuarantee.Commencement

/-- Сопоставляются два независимо зафиксированных события.
Запрос на конец дня остаётся запросом на весь день.
Прямое указание на единое событие обрабатывается отдельно в Dispatch. -/
def checked (s : Stamp) (q : When) : Except Issue Bool :=
  match q with
  | .endOfDay _ => s.reached q
  | .atMoment t => Dispatch.comparison s (Stamp.exact t)
  | .undatedOrder d => Dispatch.comparison s ⟨d,none⟩

theorem events (s t : Stamp) :
    checked s (.forEvent t.day t.ordinal) = BookDispatch.strict s t := by
  obtain ⟨d,o⟩ := t
  cases o <;> rfl

theorem exact_change (s : Stamp) (q : When) :
    checked s q ≠ s.reached q ↔ s.ordinal = none ∧ q = .undatedOrder s.day := by
  obtain ⟨d,n⟩ := s
  cases q with
  | endOfDay => simp [checked]
  | atMoment t => simp [checked,Dispatch.comparison,Stamp.exact,BookDispatch.strict,When.forEvent]
  | undatedOrder k =>
    by_cases e : d = k
    · subst k
      cases n <;> simp [checked,Dispatch.comparison,BookDispatch.strict,Stamp.reached,When.forEvent,When.day]
    · simp [checked,Dispatch.comparison,BookDispatch.strict,e,Ne.symm e,When.forEvent]

end Obligations.Audit.JointFive.Clock
