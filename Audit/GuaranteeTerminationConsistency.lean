import Obligations.GuaranteeTermination
import Obligations.Consistency

namespace Obligations.Audit.GuaranteeTerminationConsistency
open IndependentGuarantee.Termination Consistency

private theorem irreflexive (f : Fact) : f.before f = false := by
  cases ord : f.time.ordinal <;> simp [Fact.before,ord]

private theorem transitive (a b c : Fact) (ab : a.before b = true) (bc : b.before c = true) :
    a.before c = true := by
  by_cases x : a.time.day = b.time.day <;> by_cases y : b.time.day = c.time.day
  · have z := x.trans y
    cases ha : a.time.ordinal <;> cases hb : b.time.ordinal <;> cases hc : c.time.ordinal <;>
      simp_all [Fact.before] <;> omega
  all_goals
    have leDay (u v : Fact) (before : u.before v = true) : u.time.day ≤ v.time.day := by
      by_cases d : u.time.day = v.time.day
      · omega
      · simp [Fact.before,d] at before; omega
    have abDay := leDay a b ab
    have bcDay := leDay b c bc
    have lt : a.time.day < c.time.day := by omega
    simp [Fact.before,Nat.ne_of_lt lt,lt]

private def minimal (events : List Fact) (f : Fact) : Prop :=
  f ∈ events ∧ ∀ e ∈ events, e.before f = false

theorem candidate_iff (events : List Fact) (f : Fact) : f ∈ firstEvents events ↔ minimal events f := by
  simp [firstEvents,List.mem_filter,minimal,List.any_eq_true,Bool.not_eq_true]
  intro _
  constructor
  · intro no e he
    cases b : e.before f with
    | false => rfl
    | true =>
      have yes := List.any_eq_true.mpr (show ∃ x ∈ events, x.before f = true from ⟨e,he,b⟩)
      simp_all
  · intro no
    cases b : events.any (·.before f) with
    | false => rfl
    | true =>
      obtain ⟨e,he,before⟩ := List.any_eq_true.mp b
      rw [no e he] at before
      contradiction

theorem has_first (events : List Fact) (nonempty : events ≠ []) : ∃ f, minimal events f := by
  induction events with
  | nil => contradiction
  | cons x xs ih =>
    by_cases empty : xs = []
    · exact ⟨x,by simp [minimal,empty,irreflexive]⟩
    obtain ⟨m,mem,earliest⟩ := ih empty
    cases cmp : x.before m with
    | false => exact ⟨m,by simp [minimal,mem,cmp]; exact earliest⟩
    | true =>
      refine ⟨x,by simp,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | inXs
      · exact irreflexive _
      · cases before : y.before x with
        | false => rfl
        | true =>
          have bad := transitive y x m before cmp
          rw [earliest y inXs] at bad
          contradiction

structure History where
  events : List Fact
  missedWindow : Bool
  pastHour : Bool
  opened : Bool

inductive Conclusion where
  | computed (a : Access) (first : List Fact)
  | candidate (f : Fact)
  | closed | firstExists

def model : Model History Unit Unit Unit Conclusion (Access × List Fact) where
  admissible _ := True
  possible a o := (o.1 = .closed ↔ a.history.events ≠ []) ∧ (∀ f, f ∈ o.2 ↔ minimal a.history.events f)
  derives a _ _ result := let h := a.history
    match result with
    | .computed status facts => status = accessAt h.events h.missedWindow h.pastHour h.opened ∧ facts = firstEvents h.events
    | .candidate f => minimal h.events f
    | .closed | .firstExists => h.events ≠ []
  satisfies o _ result := match result with
    | .computed status facts => o.1 = status ∧ o.2 = facts
    | .candidate f => f ∈ o.2
    | .closed => o.1 = .closed
    | .firstExists => ∃ f, f ∈ o.2
  gap _ _ := False

theorem termination_realizable : JointlyRealizable model := by
  intro a _
  let h := a.history
  have closed : accessAt h.events h.missedWindow h.pastHour h.opened = .closed ↔ h.events ≠ [] := by
    cases h.events <;> simp [accessAt,List.isEmpty]
    cases h.missedWindow <;> cases h.pastHour <;> cases h.opened <;> decide
  refine ⟨(_,firstEvents h.events),⟨closed,candidate_iff _⟩,?_⟩
  intro _ _ f rule
  cases f with
  | computed _ _ => exact ⟨rule.1.symm,rule.2.symm⟩
  | candidate f => exact (candidate_iff _ _).mpr rule
  | closed => exact closed.mpr rule
  | firstExists =>
    obtain ⟨f,hf⟩ := has_first _ rule
    exact ⟨f,(candidate_iff _ _).mpr hf⟩

theorem termination_compatible : Compatible model := joint_implies_compatible _ termination_realizable

end Obligations.Audit.GuaranteeTerminationConsistency
