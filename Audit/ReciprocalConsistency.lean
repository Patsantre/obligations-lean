import Obligations.ReciprocalPerformance
import Obligations.Consistency

namespace Obligations.Audit.ReciprocalConsistency
open ReciprocalPerformance Consistency
open PerformanceTerm (Window)

structure History (P A : Type) where
  exchange : Exchange P A
  terms : Terms
  journal : Journal
  plaintiff : Side
  defence : Option Declaration

private def affected (h : History P A) (day : Nat) : Except Issue Nat :=
  match h.defence with
  | none => .ok 0
  | some d => exercised h.exchange h.terms h.journal h.plaintiff.other d.measure d.risk d.delivered d.qty day

/-- Все размеры требований рассматриваются по одной истории и одному
заявлению. Иные основания защиты в натуре за пределами ст. 328 открыты. -/
private def available (h : History P A) (day qty : Nat) : Prop :=
  let s := h.exchange
  let defendant := h.plaintiff.other
  let left := remaining s h.journal defendant day
  let delivered := supplied s h.journal defendant day
  let given := supplied s h.journal h.plaintiff day
  0 < qty ∧ ∃ shield, affected h day = .ok shield ∧ qty + shield ≤ left ∧
    (h.terms.courtWithoutOwnPerformance h.plaintiff = true ∨
      s.value defendant (delivered + qty) ≤ s.value h.plaintiff given)

private theorem ordinary (h : History P A) (day qty : Nat) (w : Window)
    (exchange : h.terms.relation = .exchange)
    (period : (h.terms.deadline h.plaintiff.other).period h.exchange h.journal
      h.plaintiff.other h.terms.calendar day = .ok (.determined w)) (due : w.last ≤ day) :
    inKind h.exchange h.terms h.journal h.plaintiff qty day {} =
      .passes328 (h.exchange.obligation h.plaintiff.other qty) ↔
      0 < qty ∧ qty ≤ remaining h.exchange h.journal h.plaintiff.other day ∧
      (h.terms.courtWithoutOwnPerformance h.plaintiff = true ∨
       h.exchange.value h.plaintiff.other (supplied h.exchange h.journal h.plaintiff.other day + qty) ≤
       h.exchange.value h.plaintiff (supplied h.exchange h.journal h.plaintiff day)) := by
  simp [inKind,Id.run,exchange,period,Nat.not_lt_of_ge due]
  repeat' split <;> cases _b : h.terms.courtWithoutOwnPerformance h.plaintiff <;> simp_all [Nat.pos_iff_ne_zero] <;> omega

private theorem passes_iff (h : History P A) (day qty : Nat) (w : Window)
    (exchange : h.terms.relation = .exchange)
    (period : (h.terms.deadline h.plaintiff.other).period h.exchange h.journal
      h.plaintiff.other h.terms.calendar day = .ok (.determined w)) (due : w.last ≤ day) :
    suit h.exchange h.terms h.journal h.plaintiff qty day h.defence {} =
      .ok (.passes328 (h.exchange.obligation h.plaintiff.other qty)) ↔ available h day qty := by
  let left := remaining h.exchange h.journal h.plaintiff.other day
  have judge := ordinary h day qty w exchange period due
  by_cases outside : qty = 0 ∨ left < qty
  · have no : ¬ available h day qty := by
      intro ⟨positive,shield,_,bound,_⟩
      change qty + shield ≤ left at bound
      omega
    change qty = 0 ∨ remaining h.exchange h.journal h.plaintiff.other day < qty at outside
    simp [suit,exchange,outside,pure,Except.pure,bind,Except.bind,no]
  · change ¬ (qty = 0 ∨ remaining h.exchange h.journal h.plaintiff.other day < qty) at outside
    cases df : h.defence with
    | none => simp [suit,exchange,outside,available,affected,df,bind,Except.bind,pure,Except.pure,judge]
    | some d =>
      cases effect : exercised h.exchange h.terms h.journal h.plaintiff.other d.measure d.risk d.delivered d.qty day with
      | error err => simp [suit,exchange,outside,available,affected,df,effect,bind,Except.bind,pure,Except.pure]
      | ok shield =>
        simp [suit,exchange,outside,available,affected,df,effect,bind,Except.bind,pure,Except.pure,judge]
        split <;> simp_all <;> omega

def model : Model (History P A) Unit Unit Nat Bool (Nat → Prop) where
  admissible a := a.knownThrough.before a.cut = false ∧ a.history.terms.relation = .exchange ∧
    ∃ w, (a.history.terms.deadline a.history.plaintiff.other).period a.history.exchange a.history.journal
      a.history.plaintiff.other a.history.terms.calendar a.cut.day = .ok (.determined w) ∧ w.last ≤ a.cut.day
  possible a out := ∀ n, out n ↔ available a.history a.cut.day n
  derives a _ qty b := let h := a.history
    b = true ↔ suit h.exchange h.terms h.journal h.plaintiff qty a.cut.day h.defence {} =
      .ok (.passes328 (h.exchange.obligation h.plaintiff.other qty))
  satisfies o qty b := b = true ↔ o qty
  gap a qty := ∃ issue, suit a.history.exchange a.history.terms a.history.journal
    a.history.plaintiff qty a.cut.day a.history.defence {} = .error issue

theorem reciprocal_realizable : JointlyRealizable (model (P := P) (A := A)) := by
  intro a valid
  obtain ⟨_,exchange,w,period,due⟩ := valid
  refine ⟨available a.history a.cut.day,fun _ => Iff.rfl,?_⟩
  intro _ qty b proof
  exact proof.trans (passes_iff _ _ _ _ exchange period due)

/-- Все положительные части допустимого требования по тем же отделимым
единицам проходят проверку при тех же предоставлениях и том же заявлении. -/
theorem smaller_claim (h : History P A) (day large small : Nat) (positive : 0 < small)
    (within : small ≤ large) (passes : available h day large) : available h day small := by
  obtain ⟨_,shield,applied,room,permission⟩ := passes
  refine ⟨positive,shield,applied,by omega,?_⟩
  rcases permission with special | covered
  · exact Or.inl special
  · apply Or.inr
    apply Nat.le_trans _ covered
    have le := Nat.add_le_add_left within (supplied h.exchange h.journal h.plaintiff.other day)
    cases side : h.plaintiff.other <;> simp only [side,Exchange.value] at *
    · exact Nat.mul_le_mul_right _ le
    · exact le

theorem reciprocal_compatible : Compatible (model (P := P) (A := A)) :=
  joint_implies_compatible _ reciprocal_realizable

end Obligations.Audit.ReciprocalConsistency
