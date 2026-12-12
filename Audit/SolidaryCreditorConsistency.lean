import Obligations.SolidaryCreditors
import Obligations.Consistency

namespace Obligations.Audit.SolidaryCreditorConsistency
open SolidaryCreditors PluralObligation Consistency

structure History (P : Type) (n face : Nat) where
  parties : Parties P n
  opening : External n face
  terms : Terms n
  notices : List (Demand n)
  recipient : Fin n
  actual : P
  authority : ProperRecipient.Authority
  amount : Nat

variable [DecidableEq P]

private def result (h : History P n face) (day : Nat) :=
  receive h.opening h.parties h.terms h.notices day h.recipient h.actual h.authority h.amount

structure Outcome (n : Nat) where
  route : Direction n
  balance : Except ReceiptIssue Nat

inductive Finding (n : Nat) where
  | route (r : Direction n)
  | balance (result : Except ReceiptIssue Nat)

def model : Model (History P n face) Unit Unit (Fin n) (Finding n) (Outcome n) where
  admissible a := a.knownThrough.before a.cut = false
  possible a o :=
    let h := a.history
    o.route.represents (fun i => ∃ d ∈ h.notices, d.effectiveBy h.terms a.cut.day = true ∧ d.claimant = i) ∧
    o.balance = (checkRecipient h.parties o.route h.recipient h.actual h.authority).map
      (fun _ => h.opening.remaining - h.amount)
  derives a _ i f := match f with
    | .route r => r = direction a.history.terms a.history.notices a.cut.day
    | .balance b => b = (result a.history a.cut.day).map (fun p => p.account.claimAmount i)
  satisfies o _ f := match f with
    | .route r => r = o.route
    | .balance b => b = o.balance
  gap a _ := direction a.history.terms a.history.notices a.cut.day = .competing

theorem creditors_realizable : JointlyRealizable (model (P := P) (n := n) (face := face)) := by
  intro a _
  let h := a.history
  let route := direction h.terms h.notices a.cut.day
  let check := checkRecipient h.parties route h.recipient h.actual h.authority
  refine ⟨⟨route,check.map (fun _ => h.opening.remaining - h.amount)⟩,
    ⟨direction_represents _ _ _,rfl⟩,?_⟩
  intro _ i f proof
  cases f with
  | route => exact proof
  | balance b =>
    subst b
    change ((result h a.cut.day).map _) = check.map _
    have conserved := h.opening.conserved h.recipient h.amount
    have credited : h.opening.creditable h.recipient h.amount = min h.amount h.opening.remaining := by
      simp [Account.creditable,Account.claimAmount]
    rw [credited] at conserved
    have remaining : (h.opening.post h.recipient h.amount).remaining = h.opening.remaining - h.amount := by omega
    cases chk : check <;> simp [result,receive,show checkRecipient h.parties
      (direction h.terms h.notices a.cut.day) h.recipient h.actual h.authority = check from rfl,
      chk,Except.map,bind,Except.bind,pure,Except.pure,Account.claimAmount,remaining]

theorem creditors_compatible : Compatible (model (P := P) (n := n) (face := face)) :=
  joint_implies_compatible _ creditors_realizable

end Obligations.Audit.SolidaryCreditorConsistency
