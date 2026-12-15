import Audit.BookLossShareCredits
namespace Obligations.Audit.BookLossShare
open PluralObligation Recourse
open BookMatrix (drop fill erase plus minus fill_spec single point le_total)
variable {n face : Nat}

/-- Contractual acts are supplied by the internal agreement. -/
inductive Act where
  | loan (principal : Nat)
  | transfer (item : String)
  | work (description : String)
  | service (description : String)
  deriving DecidableEq

inductive Outcome (n : Nat) where
  | pending
  | agreement (terms : Fin n → List Act)
  | statutory (gross : Fin n → Option Nat)

def settle (a : External n face) (d : Division n face) (payer : Fin n)
    (r : Recovery d payer) (contract : Option (Fin n → List Act)) :=
  if a.attributed payer = face then
    match contract with
    | some terms => Outcome.agreement terms
    | none => Outcome.statutory r.gross
  else .pending

def start (n face : Nat) : External n face := Account.start .solidaryDebtors

theorem extinguish (a : External n face) (payer : Fin n) (counter : Nat) :
    let pair := effectiveSetoff a payer counter
    pair.1.remaining = a.remaining - counter ∧ pair.2 = counter - a.remaining ∧
    pair.1.remaining + counter = pair.2 + a.remaining := by
  simp only [effectiveSetoff,BookDemand.paid,Account.creditable,Account.claimAmount]
  refine ⟨trivial,?_,?_⟩ <;> omega

theorem form_independent (a : External n face) (payer : Fin n) (counter : Nat)
    (d : Division n face) (r : Recovery d payer) (contract : Option (Fin n → List Act)) :
    settle (effectiveSetoff a payer counter).1 d payer r contract =
      settle (a.post payer counter) d payer r contract := rfl

theorem full (payer : Fin n) (k : Nat) (enough : face ≤ k) :
    let a := (effectiveSetoff (start n face) payer k).1
    a.attributed payer = face ∧ (∀ i, a.claimAmount i = 0) := by
  have bal : (start n face).remaining = face := by
    simp [start,Account.start,Account.remaining,Account.received]
  constructor
  · simp [effectiveSetoff,Account.post,Account.attributed,Account.creditable,
      Account.claimAmount,bal,Nat.min_eq_right enough,start,Account.start,
      Account.remaining,Account.received]
  intro i
  exact Account.fullPaymentReleasesAll _ payer i k (by rw [bal]; exact enough)

theorem priority (a : External n face) (d : Division n face) (payer : Fin n)
    (r : Recovery d payer) (terms : Fin n → List Act) (paid : a.attributed payer = face) :
    settle a d payer r (some terms) = .agreement terms ∧
    settle a d payer r none = .statutory r.gross := by
  simp [settle,paid]

theorem no_early_branch (payer : Fin n) (k : Nat) (short : k < face)
    (d : Division n face) (r : Recovery d payer) (contract : Option (Fin n → List Act)) :
    settle ((start n face).post payer k) d payer r contract = .pending := by
  have h : ((start n face).post payer k).attributed payer = k := by
    simp [Account.post,Account.attributed,Account.creditable,Account.claimAmount,
      start,Account.start,Account.remaining,Account.received,Nat.min_eq_left (Nat.le_of_lt short)]
  simp [settle,h,Nat.ne_of_lt short]

end Obligations.Audit.BookLossShare
