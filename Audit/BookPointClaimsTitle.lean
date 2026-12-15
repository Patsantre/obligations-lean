import Audit.BookSecurityGapsCore
import Audit.BookAssentTests
import Obligations.AssignmentWarranty
import Obligations.DebtAssumption
namespace Obligations.Audit.BookPointClaims
open ClaimTransfer
open Surety (Moment)
variable {K P I : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]
set_option maxHeartbeats 1200000

theorem sources (a b : Bool) (e : StatutoryEvent) :
    (Route.agreement a b).established = (Route.byLaw e b).established ↔
      a = true ∨ b = false := by cases a <;> cases b <;> simp [Route.established]

theorem whole (n : Nat) (cash consent : Bool) :
    ({} : Scope).divide n cash consent = .ok ⟨n,false⟩ := by
  simp [Scope.divide,Portion.resolve,bind,Except.bind,pure,Except.pure]

theorem outsider (n : Notice K P) (p : Proposal K P) (cut : Moment)
    (a : n.sender ≠ p.move.fromParty) (b : n.sender ≠ p.move.toParty) :
    n.state p cut = .ok .absent := by
  simp [Notice.state,a,b,pure,Except.pure]

theorem incomplete (s : Series K P I) (deal : K) (cut : Moment)
    (early : s.base.completeThrough.before cut = true) :
    s.stageFor deal cut = .error .incompleteHistory := by
  simp [Series.stageFor,early,bind,Except.bind,throw,MonadExceptOf.throw]

theorem nature (b : Statutory.Basis K) :
    b.application .agreementForm [] = .ok .natureOfTransfer ∧
    b.application .timeByContract [] = .ok .natureOfTransfer ∧
    b.application .sellerWarranty [] = .ok .natureOfTransfer := by
  exact ⟨rfl,rfl,rfl⟩

theorem requirements (r : Admission.Review P) :
    r.approvalsAndCovenantsMet = true ↔ r.lawForbids = false ∧
      r.missingAtTransfer = [] ∧ r.covenantBroken = false := by
  cases h : r.missingAtTransfer <;> simp [h,List.isEmpty,Admission.Review.approvalsAndCovenantsMet,and_assoc]

def identityCase (i : Admission.Identity) :=
  let c : Admission.Case Nat Nat Nat := {ledger := BookAssent.deal true false .book2016,identity := i}
  (c.review ⟨8,0⟩).map Admission.Review.missingAtTransfer

theorem identity :
    identityCase .essential = .ok [2] ∧ identityCase .declaredOnly = .ok [] ∧
    identityCase .unresolved = .error .identityEvidence := by exact ⟨rfl,rfl,rfl⟩

end Obligations.Audit.BookPointClaims
