import Audit.BookCessionRiskSale
namespace Obligations.Audit.BookCessionRisk
open ClaimTransfer
open Surety (Moment)
open ClaimTransfer.Warranty
variable {K P I : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def guarantee (limit : Nat) : Surety.Terms String String :=
  { id := "поручительство",debtor := right.claim.debtor,creditor := b.contract.assignee,
    surety := b.contract.assignor,formation := .writtenAgreement,
    scope := .specified right.claim.id,effectiveFrom := 4,totalPaymentLimit := some limit}

def ask (paid day : Nat) (invalid : Bool) (limit : Option Nat) :=
  (sale paid invalid).suretyPrincipal (limit.map guarantee) (t day) (t 25)

def result (paid day : Nat) (invalid : Bool) (limit : Option Nat) : Except Problem (List Nat) := do
  let c := sale paid invalid
  let defects ← c.review (t day) (t 25)
  let r ← c.recovery refund (t day) (t 25)
  let (evidence,amount) ← match ask paid day invalid limit with
    | .error .evidence => pure (1,0)
    | .error e => throw e
    | .ok none => pure (0,0)
    | .ok (some o) =>
      if o.debtor != b.contract.assignor || o.creditor != b.contract.assignee then throw .source
      match o.content with
      | .perform n => pure (0,n)
      | _ => throw .scope
  return [defects.breaches.length,r.returnDue,r.lossDue,evidence,amount]

theorem separate (paid : Nat) :
    quote paid false = .ok (0,0) ∧ quote paid true = .ok (7000,0) ∧
    ask paid 21 false none = .ok none ∧
    ask 1000 20 false (some 11000) = .ok none ∧
    ask 1000 21 false (some 11000) =
      .ok (some ⟨b.contract.assignor,b.contract.assignee,.perform 9000⟩) ∧
    ask 1000 21 false (some 4500) =
      .ok (some ⟨b.contract.assignor,b.contract.assignee,.perform 4500⟩) ∧
    ask 10000 21 false (some 11000) = .ok none ∧
    ask 1000 21 true (some 4500) = .error .evidence := by
  obtain ⟨a,b⟩ := contrast paid
  exact ⟨a,b,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookCessionRisk
