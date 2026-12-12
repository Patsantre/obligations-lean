import Obligations.AssumedRights
import Obligations.Consistency

namespace Obligations.Audit.AssumedActConsistency
open DebtAssumption Consistency
open Surety (Moment)

structure History (K P I A : Type) where
  file : File K P I
  state : Running K P file.debt.claim.quantity
  decision : Decision
  rights : Rights K P
  side : SideDuty K P A

variable [DecidableEq K] [DecidableEq P] [DecidableEq I]

private def supported (h : History K P I A) (cut known : Moment) : Prop :=
  let r := h.file.agreement.ref
  h.file.atTime cut known = .ok (h.state,h.decision) ∧ h.rights.ref = r ∧
  h.side.contract = r.contract ∧ h.side.debt = r.debt ∧ h.side.duty.debtor = r.original ∧
  h.side.duty.creditor = r.creditor

private def inclusion (h : History K P I A) (cut known : Moment) : Except Problem Bool :=
  if h.rights.excluded.any (fun e => e.right == .act h.side.id && !cut.before e.effective && !known.before e.known)
    then .ok false
  else if h.rights.excluded.any (fun e => e.right == .act h.side.id && !cut.before e.effective)
    then .error .evidence
  else .ok true

private theorem includes_result (h : History K P I A) (cut known : Moment) :
    h.rights.includes h.rights.ref (.act h.side.id) cut known = inclusion h cut known := by
  let applies := fun (e : Exclusion K) => e.right == .act h.side.id && !cut.before e.effective
  let visible := fun (e : Exclusion K) => !known.before e.known
  have hits (xs : List (Exclusion K)) :
      (xs.filter applies).any visible = xs.any (fun e => applies e && visible e) ∧
      (xs.filter applies).isEmpty = !xs.any applies := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons x xs ih =>
      cases flag : applies x <;> simp [List.filter,flag,ih,List.any_cons] <;> rfl
  obtain ⟨seen,empty⟩ := hits h.rights.excluded
  unfold Rights.includes inclusion
  simp only [bne_self_eq_false, Bool.false_eq_true, if_false]
  change (if (h.rights.excluded.filter applies).any visible then _ else _) = _
  rw [seen]
  change (if h.rights.excluded.any (fun e => applies e && visible e) then _ else
      if !(h.rights.excluded.filter applies).isEmpty then _ else _) =
    (if h.rights.excluded.any (fun e => applies e && visible e) then _ else
      if h.rights.excluded.any applies then _ else _)
  rw [empty]
  cases h.rights.excluded.any (fun e => applies e && visible e) <;>
    cases h.rights.excluded.any applies <;> rfl

private def actionable (h : History K P I A) (cut : Moment) :=
  h.decision.mode.owesIncoming && !cut.before h.side.due && !h.side.performed.any (fun t => !cut.before t)

private def expected (h : History K P I A) (cut known : Moment) : Except Problem (Option (Obligation P A)) :=
  if actionable h cut then (inclusion h cut known).map
    (fun included => if included then some {h.side.duty with debtor := h.file.agreement.ref.incoming} else none)
  else .ok none

theorem act_result (h : History K P I A) (cut known : Moment) (valid : supported h cut known) :
    h.file.incomingAct h.rights h.side cut known = expected h cut known := by
  obtain ⟨state,scope,contract,debt,debtor,creditor⟩ := valid
  have incl := includes_result h cut known
  rw [scope] at incl
  cases incoming : h.decision.mode.owesIncoming <;> cases due : cut.before h.side.due <;>
    cases done_ : h.side.performed.any (fun t => !cut.before t) <;>
    simp [File.incomingAct,Agreement.duties,state,scope,contract,debt,debtor,creditor,incoming,due,done_,
      expected,actionable,incl,bind,Except.bind,pure,Except.pure]
  cases inclusion h cut known <;> rfl

inductive Conclusion (P A : Type) where
  | act (value : Except Problem (Option (Obligation P A)))
  | included (value : Except Problem Bool)
  | obligation (duty : Obligation P A)

def model (K P I A : Type) [DecidableEq K] [DecidableEq P] [DecidableEq I] :
    Model (History K P I A) Unit Unit Unit (Conclusion P A)
      (Except Problem Bool × Except Problem (Option (Obligation P A))) where
  admissible a := supported a.history a.cut a.knownThrough
  possible a o := let h := a.history
    o.1 = inclusion h a.cut a.knownThrough ∧ o.2 = expected h a.cut a.knownThrough ∧
    ∀ duty, o.2 = .ok (some duty) → duty.debtor = h.file.agreement.ref.incoming ∧
      duty.creditor = h.side.duty.creditor ∧ duty.content = h.side.duty.content
  derives a _ _ f := let h := a.history
    match f with
    | .act v => v = h.file.incomingAct h.rights h.side a.cut a.knownThrough
    | .included v => v = h.rights.includes h.rights.ref (.act h.side.id) a.cut a.knownThrough
    | .obligation duty => h.file.incomingAct h.rights h.side a.cut a.knownThrough = .ok (some duty)
  satisfies o _ f := match f with
    | .act v => v = o.2
    | .included v => v = o.1
    | .obligation duty => o.2 = .ok (some duty)
  gap _ _ := False

theorem act_realizable : JointlyRealizable (model K P I A) := by
  intro a valid
  refine ⟨(_,_),⟨rfl,rfl,?_⟩,?_⟩
  · intro duty decision
    change expected a.history a.cut a.knownThrough = .ok (some duty) at decision
    unfold expected at decision
    split at decision
    · cases inc : inclusion a.history a.cut a.knownThrough with
      | error _ => simp [inc,Except.map] at decision
      | ok allowed =>
        cases allowed <;> simp [inc,Except.map] at decision
        subst duty
        exact ⟨rfl,rfl,rfl⟩
    · simp at decision
  · intro _ _ f rule
    have result := act_result a.history a.cut a.knownThrough valid
    cases f with
    | act _ => exact rule.trans result
    | included _ => exact rule.trans (includes_result ..)
    | obligation _ => exact result.symm.trans rule

theorem act_compatible : Compatible (model K P I A) := joint_implies_compatible _ act_realizable

end Obligations.Audit.AssumedActConsistency
