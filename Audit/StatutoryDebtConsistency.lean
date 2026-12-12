import Obligations.StatutoryDebtAccount
import Obligations.Consistency

namespace Obligations.Audit.StatutoryDebtConsistency
open StatutoryDebt Consistency
open Surety (Moment)

structure History (K P I : Type) where
  ledger : Case K P I
  heir : P
  value : Option Nat
  accepted : Moment

variable [DecidableEq K] [DecidableEq P] [DecidableEq I]

private def supported (h : History K P I) (cut known : Moment) : Prop :=
  let c := h.ledger
  let r := c.ref
  c.ground = .inheritance (.decided true r.occurred) (.decided true r.occurred)
    (.decided true h.accepted) [⟨h.heir,.decided true h.accepted,h.value⟩] ∧
  c.consent = .ordinary ∧
  (r.debt = c.debt.claim.id ∧ r.contract = c.debt.contract ∧
    r.predecessor = c.debt.claim.debtor ∧ r.creditor = c.debt.claim.creditor) ∧
  (r.creditor ≠ r.predecessor ∧ h.heir ≠ r.creditor ∧ h.heir ≠ r.predecessor) ∧
  (cut.before c.debt.time = false ∧ known.before cut = false ∧ r.occurred.before c.debt.time = false ∧
    (!c.debt.includeOpening && r.occurred == c.debt.time) = false ∧ c.establishedThrough.before known = false ∧
    c.debt.through.before cut = false) ∧
  (h.accepted.before r.occurred = false ∧ known.before h.accepted = false ∧ known.before r.occurred = false)

private def position (h : History K P I) (cut : Moment) : Outcome P :=
  if cut.before h.ledger.ref.occurred then ⟨.original,[⟨h.ledger.ref.predecessor,.unlimited⟩],none⟩
  else ⟨.passed,[⟨h.heir,.estate h.value⟩],some h.ledger.ref.occurred⟩

private def limit (h : History K P I) (cut : Moment) (debt spent : Nat) : Except Issue Nat :=
  if cut.before h.ledger.ref.occurred then .ok debt else
    match h.value with
    | none => if debt = 0 then .ok 0 else .error .valuation
    | some value => if value < spent then .error .capacity else .ok (min debt (value-spent))

inductive Finding (P A : Type) where
  | transition (value : Except Issue (Outcome P))
  | liability (value : Except Issue Nat)
  | balance (value : Except Issue (Balance P A))

def model (K P I A : Type) [DecidableEq K] [DecidableEq P] [DecidableEq I] :
    Model (History K P I) Unit (List (Assent K P)) (Nat × Nat × (I → Nat → A))
      (Finding P A) (Outcome P × (Nat → Nat → Except Issue Nat) × ((I → Nat → A) → Except Issue (Balance P A))) where
  admissible a := supported a.history a.cut a.knownThrough
  possible a o := let h := a.history
    o.1 = position h a.cut ∧ o.2.1 = limit h a.cut ∧
    ∀ debt spent amount, o.2.1 debt spent = .ok amount → amount ≤ debt
  derives a votes q f := let h := a.history
    let c := {h.ledger with assents := votes}
    match f with
    | .transition v => v = c.atTime a.cut a.knownThrough
    | .liability v => ∃ out holder, c.atTime a.cut a.knownThrough = .ok out ∧ holder ∈ out.holders ∧
        v = holder.amount q.1 q.2.1
    | .balance v => v = c.balance a.cut a.knownThrough q.2.2
  satisfies o q f := match f with
    | .transition v => v = .ok o.1
    | .liability v => v = o.2.1 q.1 q.2.1
    | .balance v => v = o.2.2 q.2.2
  gap _ _ := False

theorem inheritance_realizable : JointlyRealizable (model K P I A) := by
  intro a valid
  let h := a.history
  obtain ⟨ground,ordinary,scope,actors,dates,times⟩ := valid
  have event : h.ledger.atTime a.cut a.knownThrough = .ok (position h a.cut) :=
    h.ledger.singleHeir _ _ _ _ _ ground ordinary scope actors dates times
  refine ⟨(position h a.cut,limit h a.cut,h.ledger.balance a.cut a.knownThrough),⟨rfl,rfl,?_⟩,?_⟩
  · intro debt spent amount result
    change limit h a.cut debt spent = .ok amount at result
    unfold limit at result
    split at result
    · cases result; exact Nat.le_refl _
    · cases val : h.value with
      | none =>
        simp only [val] at result
        split at result <;> cases result
        exact Nat.zero_le _
      | some value =>
        simp only [val] at result
        split at result <;> cases result
        exact Nat.min_le_left ..
  · intro votes q f law
    have unchanged := h.ledger.ordinaryIgnoresAssents ordinary votes a.cut a.knownThrough
    cases f with
    | transition v => exact law.trans (unchanged.trans event)
    | balance v => exact law.trans (h.ledger.balanceIgnoresAssents ordinary votes _ _ _)
    | liability v =>
      obtain ⟨out,holder,read,mem,rfl⟩ := law
      have eq := Except.ok.inj (read.symm.trans (unchanged.trans event))
      subst out
      change holder.amount q.1 q.2.1 = limit h a.cut q.1 q.2.1
      cases prior : a.cut.before h.ledger.ref.occurred <;> simp [position,prior] at mem <;> subst holder
      · cases value : h.value <;> simp [Holder.amount,limit,prior,value,Surety.Heir.available]
      · simp [Holder.amount,limit,prior]

theorem inheritance_compatible : Compatible (model K P I A) := joint_implies_compatible _ inheritance_realizable

end Obligations.Audit.StatutoryDebtConsistency
