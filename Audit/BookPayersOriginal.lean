import Audit.BookPayersControl
namespace Obligations.Audit.BookPayers
open IndependentGuarantee.Variation ReturnCapacity

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
open ReturnRegister
variable (ls : List (RecoveryLine K)) (cs : List (Row K)) (t : Moment)


open IndependentGuarantee.BeneficiaryLiability (Issue)

open Lean in
elab "payerImpl%" : term => do
  let n := Name.num `_private.Obligations.BeneficiaryLiability 0 ++
    `Obligations.IndependentGuarantee.BeneficiaryLiability.returnsFor
  return mkConst n

def source {P : Type} (book : Recovery P K) (id : K) : Except Issue (Nat × Nat) :=
  payerImpl% book id

def read (payments : List (Row String)) (id : String) :=
  source (P := String)
    {regular := 430,bySeparatePermission := 20,repaid := sum Reimbursement.amount payments,
      onPrincipal := none,outlays := lines,returns := payments} id

def namedToday : List (Row String) :=
  [⟨day,.principal,none,420⟩,⟨day,.principal,some "д",30⟩]

def entire : List (Row String) := [⟨day,.principal,none,450⟩]
def both : List (Row String) := [⟨day,.principal,none,420⟩,⟨day,.surety,none,30⟩]

theorem later :
    accepted lines (wires true) ∧ uniquePair (attainable lines (wires true) "т") ∧
    read (wires true) "т" = .error .reimbursement ∧
    read namedToday "т" = .ok (420,0) ∧ read namedToday.reverse "т" = .ok (420,0) :=
  ⟨rfl,competing.2.2,rfl,rfl,rfl⟩

theorem payers :
    read entire "т" = .ok (420,0) ∧ read entire "д" = .ok (30,0) ∧
    accepted lines both ∧ read both "т" = .error .reimbursement ∧
    read stages "т" = .error .reimbursement :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookPayers
