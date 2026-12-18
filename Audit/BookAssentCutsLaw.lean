import Audit.BookAssentCutsFile
import Audit.StatutoryFundingConsistency
import Lean.Meta.Tactic.Unfold
namespace Obligations.Audit.BookAssentCuts
open ClaimTransfer BookAssetCuts BookPaperCuts
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

open Statutory

def permitted (excluded intent : Bool) :=
  (Funding.insurance true true excluded intent).applies

theorem exception (excluded intent : Bool) :
    permitted excluded intent = true ↔ excluded = false ∨ intent = true := by
  cases intent
  · cases excluded <;> decide
  · exact iff_of_true (intentionalLoss excluded) (Or.inr rfl)

theorem byNature (excluded intent : Bool) :
    (issue excluded intent).application .agreementForm [] = .ok .natureOfTransfer ∧
    (issue excluded intent).application .timeByContract [] = .ok .natureOfTransfer ∧
    (issue excluded intent).application .sellerWarranty [] = .ok .natureOfTransfer :=
  BookPointClaims.nature _

theorem classified (excluded intent : Bool) :
    titleAt (insurance excluded intent (some 1)) = .ok (.passed,4,1) ↔
      excluded = false ∨ intent = true := by
  rw [← exception]
  cases excluded <;> cases intent <;> simp [permitted,Funding.applies,branches.1,
    branches.2.1,branches.2.2.1] <;> rfl

def policyResult (excluded intent : Bool) (qty : Option Nat) :
    Except Statutory.Problem (Finding × Nat × Nat) :=
  if permitted excluded intent then
    match qty with
    | some 0 => .ok (.noEvent,2,1)
    | some 1 => .ok (.passed,4,1)
    | _ => .error .allocation
  else .ok (.noEvent,2,1)

open Lean Elab Tactic in
elab "openStatute" : tactic => do
  for k in [`prepare,`portion] do
    let n := Name.num `_private.Obligations.StatutoryTransfer 0 ++
      `Obligations.ClaimTransfer.Statutory.Case ++ k
    liftMetaTactic1 fun g => Lean.Meta.unfoldTarget g n

theorem overflow (excluded intent : Bool) (n : Nat) :
    let c := insurance excluded intent (some (n+2))
    c.receipts.principal c.ledger.proposal 500 c.ledger.claim.item last = .error .allocation := by
  let h : StatutoryFundingConsistency.Payment Nat Nat Item :=
    ⟨buy,500,501,.money 7,1,some (n+2),1⟩
  have e := StatutoryFundingConsistency.credit_once h 1 last rfl (by change (1:Nat) ≠ 0; decide)
  have r : (if n+2 ≤ 1 then (Except.ok (n+2) : Except Statutory.Problem Nat)
    else .error .allocation) = .error .allocation := by rw [if_neg (by omega)]
  exact e.trans r

theorem payment (excluded intent : Bool) (qty : Option Nat) :
    titleAt (insurance excluded intent qty) = policyResult excluded intent qty := by
  cases qty with
  | none => cases excluded <;> cases intent <;> rfl
  | some n =>
    cases n with
    | zero => cases excluded <;> cases intent <;> rfl
    | succ n =>
      cases n with
      | zero => cases excluded <;> cases intent <;> rfl
      | succ n =>
        unfold titleAt Statutory.Case.atTime
        openStatute
        have basisEq : (insurance excluded intent (some (n+1+1))).basis =
          Basis.performance (.insurance true true excluded intent) 500 := rfl
        simp only [basisEq,overflow]
        cases excluded <;> cases intent <;> rfl

theorem eligible (excluded intent : Bool) (qty : Option Nat) :
    titleAt (insurance excluded intent qty) = .ok (.passed,4,1) ↔
      qty = some 1 ∧ (excluded = false ∨ intent = true) := by
  rw [payment,policyResult,← exception]
  split
  · rename_i h
    rw [and_iff_left h]
    split <;> simp_all
  · simp_all

end Obligations.Audit.BookAssentCuts
