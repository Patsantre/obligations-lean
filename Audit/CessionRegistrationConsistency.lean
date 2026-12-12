import Obligations.AssignmentForm
import Obligations.Consistency

namespace Obligations.Audit.CessionRegistrationConsistency
open ClaimTransfer Formality Consistency

structure History (K P I : Type) where
  facts : FileFacts K P
  ledger : File K P I
  third : Reliance P K
  registry : K

variable [DecidableEq K] [DecidableEq P] [DecidableEq I]

private def relevant (h : History K P I) (e : RegistryEntry K P) : Bool :=
  e.ref.covers h.facts.source h.ledger.proposal && e.registry == h.registry &&
    e.kind == .registered && !h.third.acquired.before e.time

private def supported (h : History K P I) (known : Surety.Moment) : Prop :=
  h.facts.publicity = .ordinary ∧ h.facts.originalRegistry = some h.registry ∧
  h.third.right = h.ledger.claim.id ∧ h.third.purchaser ≠ h.ledger.proposal.move.fromParty ∧
  h.third.purchaser ≠ h.ledger.proposal.move.toParty ∧ h.third.purchaser ≠ h.ledger.claim.debtor ∧
  h.third.acquired.before h.ledger.proposal.move.effective = false ∧
  (∀ e ∈ h.facts.entries, relevant h e = true → e.time.before h.facts.agreed = false) ∧
  ∃ doc state, h.facts.fileThrough h.third.contract h.ledger h.third.acquired known = .ok doc ∧
    doc.onTransfer = .ok state ∧ state.finding.passes = true

private def absent : Knowledge → Effect
  | .knewOrShouldKnow => .informedThirdParty
  | .neitherKnewNorShouldKnow => .protectedThirdParty
  | .unresolved => .knowledgeEvidence

theorem effect_result (h : History K P I) (known : Surety.Moment) (valid : supported h known) :
    h.facts.effectOn h.ledger h.third known = .ok
      (if h.facts.entries.any (relevant h) then .registered else absent h.third.knowledgeThen) := by
  obtain ⟨ordinary,registry,right,p1,p2,p3,afterMove,chron,doc,state,document,title,passed⟩ := valid
  let rows := h.facts.entries.filter (relevant h)
  have noBad : rows.any (fun e => e.time.before h.facts.agreed) = false := by
    cases b : rows.any (fun e => e.time.before h.facts.agreed) with
    | false => rfl
    | true =>
      obtain ⟨e,mem,early⟩ := List.any_eq_true.mp b
      have pair := List.mem_filter.mp mem
      exact Bool.noConfusion ((chron e pair.1 pair.2).symm.trans early)
  have empty (xs : List (RegistryEntry K P)) :
      (xs.filter (relevant h)).isEmpty = !xs.any (relevant h) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases b : relevant h x <;> simp [List.filter,b,ih] <;> rfl
  unfold FileFacts.effectOn
  simp [right,p1,p2,p3,document,title,passed,afterMove,bind,Except.bind,Except.mapError,pure,Except.pure]
  unfold FileFacts.registrationAt
  simp only [ordinary,registry,pure,Except.pure,bind,Except.bind]
  change (if rows.any _ then _ else _) = _
  rw [noBad]
  simp only [Bool.false_eq_true,if_false]
  change (if !rows.isEmpty then ((Except.ok Effect.registered) : Except Problem Effect) else Except.ok (absent h.third.knowledgeThen)) = _
  have em := empty h.facts.entries
  change rows.isEmpty = _ at em
  rw [em]
  by_cases existsEntry : ∃ x ∈ h.facts.entries, relevant h x = true
  · simp [existsEntry,List.any_eq_true.mpr existsEntry]
  · have no : h.facts.entries.any (relevant h) = false := by
      cases hit : h.facts.entries.any (relevant h) with
      | false => rfl
      | true => exact (existsEntry (List.any_eq_true.mp hit)).elim
    simp [existsEntry,no]

inductive Finding (K P I : Type) where
  | parties (v : Except Problem (File K P I))
  | purchaser (v : Except Problem Effect)
  | registered
  | noEntry

def model : Model (History K P I) Unit (List (RegistryEntry K P)) Unit (Finding K P I)
    (Except Problem (File K P I) × Effect) where
  admissible a := supported a.history a.knownThrough
  possible a o := let h := a.history
    o.1 = h.facts.fileThrough h.third.contract h.ledger h.third.acquired a.knownThrough ∧
    (o.2 = .registered ↔ ∃ e ∈ h.facts.entries, relevant h e = true)
  derives a rows _ f := let h := a.history
    match f with
    | .parties v => v = ({h.facts with entries := rows}).fileThrough h.third.contract h.ledger h.third.acquired a.knownThrough
    | .purchaser v => v = h.facts.effectOn h.ledger h.third a.knownThrough
    | .registered => ∃ e ∈ h.facts.entries, relevant h e = true
    | .noEntry => ¬ ∃ e ∈ h.facts.entries, relevant h e = true
  satisfies o _ f := match f with
    | .parties v => v = o.1
    | .purchaser v => v = .ok o.2
    | .registered => o.2 = .registered
    | .noEntry => o.2 ≠ .registered
  gap _ _ := False

theorem registration_realizable : JointlyRealizable (model (K := K) (P := P) (I := I)) := by
  intro a valid
  let h := a.history
  let out := if h.facts.entries.any (relevant h) then Effect.registered else absent h.third.knowledgeThen
  have iff : out = .registered ↔ ∃ e ∈ h.facts.entries, relevant h e = true := by
    rw [← List.any_eq_true]
    cases test : h.facts.entries.any (relevant h) <;> cases k : h.third.knowledgeThen <;> simp [out,test,k,absent]
  refine ⟨(_,out),⟨rfl,iff⟩,?_⟩
  intro rows _ f rule
  cases f with
  | parties v => exact rule
  | purchaser v => exact rule.trans (effect_result h _ valid)
  | registered => exact iff.mpr rule
  | noEntry => exact fun yes => rule (iff.mp yes)

theorem registration_compatible : Compatible (model (K := K) (P := P) (I := I)) :=
  joint_implies_compatible _ registration_realizable

end Obligations.Audit.CessionRegistrationConsistency
