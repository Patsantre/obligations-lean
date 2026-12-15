import Audit.BookExit
import Audit.BondConfusionConsistency
namespace Obligations.Audit.BookExit
open Consistency Composition Discharge
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {P : Type} [DecidableEq P]
variable (a : Account P)

open Confusion ClaimTransfer
variable (provider next : P)

def assignment (fromParty toParty : P) (label : String) (d : Nat) : Proposal String P :=
  {id := label,move := ⟨a.key.duty,a.key.debtor,fromParty,toParty,t a d⟩,route := .agreement true true}

def secured : Confusion.Bond P :=
  let issue : Principal P := {
    contract := a.key.contract,dueDay := a.first,chain := {
      base := {claim := ⟨a.key.duty,a.key.debtor,a.key.creditor,.money "RUB",a.due,true,.ordinary⟩,
               opening := t a 0,completeThrough := t a 6,
               proposal := assignment a a.key.creditor provider "первая уступка" 2},
      subsequent := [⟨assignment a provider next "повторная уступка" 4,none⟩]}}
  {principal := issue,surety := {
    id := "обеспечение",debtor := a.key.debtor,creditor := a.key.creditor,surety := provider,
    scope := .specified a.key.duty,formation := .writtenAgreement,effectiveFrom := a.first,
    totalPaymentLimit := some a.rest}}

def titleAt (d : Nat) : Assessment (Confusion.Bond P × Surety.DemandFacts) Unit :=
  ⟨⟨secured a provider next,{}⟩,t a d,t a d,()⟩

def holding (d : Nat) (owner : P) :=
  ∃ o, (secured a provider next).atTime (t a d) = .ok o ∧ o.owner = owner ∧
    o.principalBalance = a.due ∧ o.coveredDue = a.rest

def titleLaw (d : Nat) (owner : P) :=
  ∃ o, Witness (BondConfusionConsistency.model P) (titleAt a provider next d) o ∧
    o.owner = owner ∧ o.principalBalance = a.due ∧ o.coveredDue = a.rest ∧
    o.againstIssuer = some ⟨a.key.debtor,owner,.perform a.due⟩ ∧
    o.againstSurety = (if owner = provider then none else some ⟨provider,owner,.perform a.rest⟩)

theorem title_exact (d : Nat) (owner : P) (positive : 0 < d) (outside : owner ≠ a.key.debtor) :
    titleLaw a provider next d owner ↔ holding a provider next d owner := by
  constructor
  · rintro ⟨o,w,who,face,cap,_⟩
    exact ⟨o,w.1.1,who,face,cap⟩
  · rintro ⟨o,seen,who,face,cap⟩
    obtain ⟨v,w⟩ := BondConfusionConsistency.bond_realizable (titleAt a provider next d) ⟨o,seen⟩
    have read : (secured a provider next).atTime (t a d) = .ok v := w.1.1
    have eq := Except.ok.inj (read.symm.trans seen)
    subst v
    refine ⟨o,w,who,face,cap,?_,?_⟩
    · have h : o.againstIssuer = (if o.owner = a.key.debtor then none else
        Money.paymentDuty a.key.debtor o.owner id (if a.first < a.first+d then o.principalBalance else 0)) :=
        w.1.2.1
      have pos := Nat.lt_trans a.positive a.smaller
      have past : a.first < a.first+d := by omega
      simp [past,Nat.not_le_of_lt past,h,who,face,outside,Money.paymentDuty,Nat.ne_of_gt pos,positive]
    · have h : o.againstSurety = (if o.owner = provider ∨ o.owner = a.key.debtor then none else
        Money.paymentDuty provider o.owner id o.coveredDue) := w.1.2.2
      simp [h,who,cap,outside,Money.paymentDuty,Nat.ne_of_gt a.positive]

end Obligations.Audit.BookExit
