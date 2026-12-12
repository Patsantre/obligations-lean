import Obligations.Security
import Obligations.Consistency

namespace Obligations.Audit.SecurityConsistency
open Security Consistency

structure History (K P J : Type) where
  loan : Installments K P
  status : LoanStatus
  calendar : PerformanceTerm.Calendar
  instrument : J → Instrument K

inductive Finding (P : Type) where
  | claim (value : Option (Obligation P Nat))
  | backing (value : Backing)
  | allocation (value : Option PaymentAllocation.Security)

structure Outcome (K P J : Type) where
  principal : Position K P
  backing : J → Backing

private def limit (i : Instrument K) (balance : Nat) : Nat :=
  i.principalLimit.elim balance (min balance)

private def allocated (i : Instrument K) (balance : Nat) : Backing → Option PaymentAllocation.Security
  | .absent => some .unsecured
  | .independentTerms => none
  | .accessory _ covered =>
    if i.method = .penalty then some .penaltyOnly
    else if covered = balance then some .securedOtherwise else none

private def conforms [DecidableEq K] (i : Instrument K) (p : Position K P) : Backing → Prop
  | .absent => i.recognizes p.id p.basis = false ∨
      (i.method ≠ .independentGuarantee ∧ limit i p.balance = 0)
  | .independentTerms => i.recognizes p.id p.basis = true ∧ i.method = .independentGuarantee
  | .accessory basis amount => i.recognizes p.id p.basis = true ∧ i.method ≠ .independentGuarantee ∧
      basis = p.basis ∧ 0 < amount ∧ amount ≤ p.balance ∧
      (∀ cap, i.principalLimit = some cap → amount ≤ cap) ∧
      (amount = p.balance ∨ i.principalLimit = some amount)

private theorem backing_conforms [DecidableEq K] (i : Instrument K) (p : Position K P) :
    conforms i p (i.backing p) := by
  cases valid : i.recognizes p.id p.basis <;> by_cases independent : i.method = .independentGuarantee <;>
    simp [Instrument.backing,valid,independent,conforms,limit]
  cases cap : i.principalLimit with
  | none => by_cases z : p.balance = 0 <;> simp [z,conforms,valid,independent,limit,cap] <;> omega
  | some maxAmount =>
    by_cases z : min p.balance maxAmount = 0 <;>
      simp [z,conforms,valid,independent,limit,cap] <;> omega

/-- Условия охвата однозначно задают результат для каждого обеспечения. -/
theorem backing_unique [DecidableEq K] (i : Instrument K) (p : Position K P) (b : Backing)
    (ok : conforms i p b) : b = i.backing p := by
  cases b with
  | absent =>
    rcases ok with invalid | ⟨dep,zero⟩
    · simp [Instrument.backing,invalid]
    · unfold limit at zero
      cases h : i.recognizes p.id p.basis <;> cases cap : i.principalLimit <;> simp_all [Instrument.backing,Option.elim]
  | independentTerms =>
    obtain ⟨valid,ind⟩ := ok
    simp [Instrument.backing,valid,ind]
  | accessory basis amount =>
    obtain ⟨valid,dep,rfl,positive,bound,within,full⟩ := ok
    have exactLimit : limit i p.balance = amount := by
      cases cap : i.principalLimit with
      | none =>
        rcases full with full | capped
        · simp [limit,cap,full]
        · simp [cap] at capped
      | some v =>
        have le := within v cap
        simp [limit,cap]
        rcases full with full | capped
        · omega
        · simp [cap] at capped
          omega
    unfold limit at exactLimit
    cases cap : i.principalLimit <;> simp_all [Instrument.backing,Option.elim,Nat.ne_of_gt positive]
    simp [Nat.ne_of_gt positive]

variable [DecidableEq K]

def model : Model (History K P J) Unit Unit J (Finding P) (Outcome K P J × (J → Instrument K)) where
  admissible a := a.knownThrough.before a.cut = false
  possible a o :=
    let h := a.history
    let day := a.cut.day
    let p := o.1.principal
    o.2 = h.instrument ∧ p.id = h.loan.id ∧ p.debtor = h.loan.debtor ∧ p.creditor = h.loan.creditor ∧
    p.balance = (if day < h.loan.openedOn then 0 else h.loan.principal - totalBy h.loan.payments day) ∧
    (match h.status with
      | .binding => p.basis = .contract ∧ p.due = min p.balance (totalBy h.loan.schedule day - totalBy h.loan.payments day)
      | .invalid term => p.basis = .restitution ∧ p.due = (match term.schedule h.calendar day with
          | .determined w => if w.last ≤ day then p.balance else 0
          | _ => 0)) ∧
    ∀ j, conforms (h.instrument j) p (o.1.backing j)
  derives a _ j f :=
    let h := a.history
    let p := loanPosition h.loan h.status h.calendar a.cut.day
    match f with
    | .claim v => v = p.claim id
    | .backing v => v = (h.instrument j).backing p
    | .allocation v => v = (h.instrument j).allocationStatus p
  satisfies o j f := match f with
    | .claim v => v = Money.paymentDuty o.1.principal.debtor o.1.principal.creditor id o.1.principal.due
    | .backing v => v = o.1.backing j
    | .allocation v => v = allocated (o.2 j) o.1.principal.balance (o.1.backing j)
  gap _ _ := False

theorem security_realizable : JointlyRealizable (model (K := K) (P := P) (J := J)) := by
  intro a _
  let h := a.history
  let p := loanPosition h.loan h.status h.calendar a.cut.day
  refine ⟨(⟨p,fun j => (h.instrument j).backing p⟩,h.instrument),?_,?_⟩
  · refine ⟨rfl,?_,?_,?_,?_,?_,fun _ => backing_conforms _ _⟩
    all_goals cases st : a.history.status <;>
      simp [p,h,loanPosition,Installments.position,Installments.positionAfterReturns,st]
    rename_i term
    cases term.schedule a.history.calendar a.cut.day <;> simp
  · intro _ j f proof
    cases f with
    | claim | backing => exact proof
    | allocation v =>
      change v = (h.instrument j).allocationStatus p at proof
      subst v
      cases eq : (h.instrument j).backing p <;> simp [model,Instrument.allocationStatus,allocated,eq]

theorem security_compatible : Compatible (model (K := K) (P := P) (J := J)) :=
  joint_implies_compatible _ security_realizable

end Obligations.Audit.SecurityConsistency
