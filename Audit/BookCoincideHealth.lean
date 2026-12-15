import Audit.BookCoincideHeirs
import Audit.SystematicSuccession
namespace Obligations.Audit.BookCoincide
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookParties ClaimTransfer ClaimTransfer.Statutory
open Surety (Moment)
variable {K P I A : Type}

open Death
variable [DecidableEq P]

def payable (payer : P) : Arrears P → List (Obligation P Nat)
  | .claim who n => demand payer who n
  | _ => []

theorem safe (payer : P) (a : Arrears P) : faithful (payable payer a) := by
  cases a <;> first | exact Or.inl rfl | exact demand_safe ..

theorem health (payer who : P) (amount : Nat) (rule : IdentityRule) :
    payable payer (Arrears.forRecipient payer who amount rule) = demand payer who amount := by
  by_cases e : payer = who
  · cases rule <;> simp [Arrears.forRecipient,e,payable,demand]
  simp [Arrears.forRecipient,e,payable]

def applyRule (payer : P) (rule : IdentityRule) : Arrears P → Arrears P
  | .claim who n => Arrears.forRecipient payer who n rule
  | other => other

theorem policy (payer : P) (r s : IdentityRule) (value : Except Death.Issue (Arrears P)) :
    (value.map (applyRule payer r)).map (payable payer) =
    (value.map (applyRule payer s)).map (payable payer) := by
  cases value with
  | error => rfl
  | ok x => cases x <;> simp [Except.map,applyRule,health]

theorem findings {Bank Place : Type} [DecidableEq Bank] (e : Event P)
    (a : MaintenancePayments.Award P) (rows : List (MaintenancePayments.Transfer Bank Place))
    (deadline cut known : Moment) (apps : List (Applicant P)) (r s : IdentityRule) :
    (e.healthArrears a rows deadline cut known apps r).map (payable a.payer) =
    (e.healthArrears a rows deadline cut known apps s).map (payable a.payer) := by
  unfold Event.healthArrears
  exact policy a.payer r s _

def literal (payer : P) : Arrears P → List (Obligation P Nat)
  | .claim who n => [⟨payer,who,.perform n⟩]
  | _ => []

theorem literal_exact (payer who : P) (amount : Nat) (rule : IdentityRule) :
    faithful (literal payer (Arrears.forRecipient payer who amount rule)) ↔
    payer ≠ who ∨ rule = .ordinary ∨ rule = .unresolved := by
  rw [faith_iff]
  by_cases e : payer = who
  · cases rule <;> simp [Arrears.forRecipient,e,literal,outward]
  simp [Arrears.forRecipient,e,literal,outward]

end Obligations.Audit.BookCoincide
