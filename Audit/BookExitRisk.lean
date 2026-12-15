import Audit.IndemnityAutonomyConsistency
import Audit.BookExit
namespace Obligations.Audit.BookExit
open Consistency Composition Discharge
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {P : Type} [DecidableEq P]
variable (a : Account P)

open IndemnityAutonomyConsistency

def risk : Indemnity.Case String P :=
  let no := Evidence.decided false (t a 0)
  let c : Indemnity.Agreement String P := {
    contract := a.key.contract,id := "покрытие",debtor := a.key.debtor,creditor := a.key.creditor,
    agreed := t a 0,kind := .other,bothInBusiness := yes a,individualParty := no,
    explicitIndemnity := yes a,clauseConcluded := yes a,clauseValid := yes a,
    risk := "запрет",target := a.key.creditor,protectedLosses := [("хранение",a.key.creditor)],
    currency := "RUB",price := some (.measured 10000 none)}
  let r : Damages.Ref String P := ⟨c.contract,c.id,a.key.duty,c.debtor,c.creditor,t a 1⟩
  {clause := c,event := ⟨r,c.risk,c.target,.decided true (t a 1),yes a,yes a,no⟩,
   market := {place := "Москва",currency := c.currency},
   losses := [⟨r,"склад","хранение",c.target,.incurred (t a 2),yes a,yes a,yes a,
    .established a.due (t a 2)⟩],
   cash := [⟨r,"оплата",c.currency,t a 3,t a 3,c.debtor,c.creditor,a.due-a.rest,.indemnity (some [])⟩],
   completeThrough := t a 6}

def riskAt : Assessment (Indemnity.Case String P) Unit := ⟨risk a,t a 4,t a 6,()⟩

def riskLaw :=
  ∃ x, Witness (model String P) (riskAt a) x ∧ x .contract = .ok a.due ∧
    x .award = .ok a.due ∧ x .balance = .ok a.rest

theorem risk_exact : riskLaw a ↔
    (risk a).contractAmount (t a 4) (t a 6) = .ok a.due ∧
    (risk a).awarded (t a 4) (t a 6) = .ok a.due ∧
    (risk a).balance (t a 4) (t a 6) = .ok a.rest := by
  constructor
  · rintro ⟨x,w,h⟩
    rw [w.1] at h
    exact h
  · intro h
    obtain ⟨x,w⟩ := indemnity_realizable (riskAt a) ⟨rfl,rfl⟩
    refine ⟨x,w,?_⟩
    rw [w.1]
    exact h

end Obligations.Audit.BookExit
