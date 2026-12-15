import Audit.BookClaimCessionTests
namespace Obligations.Audit.BookClaimHolders
open ClaimTransfer
open BookClaimCession (deal Letter)
open BookUnified (ledger105)
open BookClaimPortions (Case opening)
open BookClaimOpening (source)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def right (key : String) (amount : Nat) : Claim String String Unit :=
  ⟨key,ledger105.principal,ledger105.beneficiary,(),amount,true,.ordinary⟩
def transfer (id key buyer : String) (a b : Bool) : Proposal String String :=
  {id := id, move := ⟨key,ledger105.principal,ledger105.beneficiary,buyer,⟨10,0⟩⟩,
   route := .agreement a b}

variable (id key buyer : String) (a b : Bool) (amount : Nat)
def finding := (transfer id key buyer a b).atTime (right key amount) {} ⟨10,0⟩
theorem passed (sep : buyer ≠ ledger105.beneficiary) (pos : 0 < amount) :
    finding id key buyer a b amount = .ok .passed ↔ a = true ∧ b = true := by
  have neq := Ne.symm sep
  have nz := Nat.ne_of_gt pos
  cases a <;> cases b <;>
    simp [finding,transfer,right,Proposal.atTime,Route.established,neq,nz,
      Surety.Moment.before,bind,Except.bind,pure,Except.pure]

def owner (res : Except Issue Finding) (p : String) : Option String :=
  match res with
  | .ok .passed => some p
  | .ok .noEvent => some ledger105.beneficiary
  | _ => none

theorem common (sep : buyer ≠ ledger105.beneficiary) (pos : 0 < amount) :
    owner (finding id key buyer a b amount) buyer = some buyer ↔ a = true ∧ b = true := by
  rw [←passed id key buyer a b amount sep pos]
  cases finding id key buyer a b amount with
  | error => simp [owner]
  | ok f => cases f <;> simp [owner,Ne.symm sep]

def other (d : Case) := (source d.other).target.duty
def second (d : Case) (buyer : String) := transfer "cession2" (other d) buyer true true

def pair (d : Case) (buyer : String) :=
  buyer ≠ ledger105.beneficiary ∧ buyer ≠ ledger105.principal ∧ other d ≠ ledger105.debt ∧
  (deal buyer).atTime (right ledger105.debt (opening d).first) {} ⟨10,0⟩ = .ok .passed ∧
  (second d buyer).atTime (right (other d) (opening d).second) {} ⟨10,0⟩ = .ok .passed

theorem both (d : Case) (old : buyer ≠ ledger105.beneficiary) (debtor : buyer ≠ ledger105.principal)
    (different : other d ≠ ledger105.debt) (pos : 0 < (opening d).second) :
    pair d buyer :=
  ⟨old,debtor,different,
   (passed "cession" _ _ true true (opening d).first old (by change 0 < 290;decide)).mpr ⟨rfl,rfl⟩,
   (passed "cession2" _ _ true true _ old pos).mpr ⟨rfl,rfl⟩⟩

theorem agreement (sep : buyer ≠ ledger105.beneficiary) (pos : 0 < amount) (ev : StatutoryEvent) :
    owner (finding id key buyer a b amount) buyer = some buyer ↔
    b = true ∧ (Route.agreement a b).established = (Route.byLaw ev b).established := by
  rw [common _ _ _ _ _ _ sep pos,BookPointClaims.sources]
  cases a <;> cases b <;> decide

end Obligations.Audit.BookClaimHolders
