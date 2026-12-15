import Audit.BookFindingPayment
namespace Obligations.Audit.BookFinding
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open IndependentGuarantee.Variation
open IndependentGuarantee.Presentation (Filing)
variable {Key Party : Type} [DecidableEq Key] [DecidableEq Party]

variable (f : IndependentGuarantee.Variation.File Key Party) (m : Recourse Key Party)
  (d : Dossier Key Party) (asOf : Moment) (g : IndependentGuarantee.Terms Key Party)

open IndependentGuarantee (Transfer)
abbrev pockets := claimImpl% Exposure.pockets
abbrev loss := claimImpl% Exposure.loss

def post (proper : Option Nat) (causes : Causes) : Except Issue (Award Party Key) := do
  let empty : Shares := ⟨0,0,0⟩
  let credits ← restorationRows d.restored asOf
  if let some reimbursements := m.credits then
    if reusedReceipt credits reimbursements asOf then throw .doubleRecovery
  let recoveredBy := restoredBy credits
  let recovered := fun victim head => recoveredBy victim head asOf
  let mut paymentLoss := empty
  let mut ceiling := none
  if !causes.isEmpty then
    let book ← (f.performanceRecovery m asOf).mapError fun
      | .repaymentAllocation => Issue.reimbursement
      | e => Issue.guarantee e
    let valueAt := exposure book d.demand causes proper
    for c in credits do
      if c.2.head = .capital then
        let atCredit ← valueAt c.2.atTime
        let b := recoveredBy .guarantor .capital c.2.atTime
        let p := recoveredBy .principal .capital c.2.atTime
        if b > (pockets atCredit).bank || p > (pockets atCredit).principal || b+p > (loss atCredit) then throw .doubleRecovery
        if let some exact := d.allocation (pockets atCredit) (loss atCredit) then
          let shares ← allocate (pockets atCredit) (loss atCredit) (some exact)
          if b > shares.bank || p > shares.principal then throw .doubleRecovery
    let current ← valueAt asOf
    paymentLoss ← allocate (pockets current) (loss current) (d.allocation (pockets current) (loss current))
    ceiling := some (← netOf (pockets current).bank (recovered .guarantor .capital))
  let mut bank ← netOf paymentLoss.bank (recovered .guarantor .capital)
  let mut principal ← netOf paymentLoss.principal (recovered .principal .capital)
  let expenses ← distinct (d.expenses.filter fun e => byTime e.2.incurred asOf)
  for c in credits do
    if let .expense id := c.2.head then
      let some e := expenses.lookup id | throw .doubleRecovery
      if c.2.atTime.before e.incurred || c.2.victim != e.victim then throw .doubleRecovery
  for (id,e) in expenses do
    let causal ← match e.cause with
      | .unrelated => pure false
      | .unresolved => if e.amount = 0 || !causes.any (fun x => byTime x.2 e.incurred) then pure false else throw .lossCause
      | .attributable b => pure ((causes.lookup b).any (fun t => byTime t e.incurred))
    let amt ← netOf (if causal then e.amount else 0) (recovered e.victim (.expense id))
    if e.victim = .guarantor then bank := bank + amt else principal := principal + amt
  let duty := fun who n => Money.paymentDuty d.respondent who (Transfer.mk g.subject) n
  return ⟨paymentLoss,ceiling,bank,principal,duty g.guarantor bank,duty g.principal principal⟩


theorem post_eq (proper : Option Nat) {xs ys : Causes} (hx : functional xs)
    (hy : functional ys) (e : equalCauses xs ys) :
    post f m d asOf g proper xs = post f m d asOf g proper ys := by
  unfold post
  simp only [empty_eq e,exposure_eq _ _ e,any_eq e,lookup_eq hx hy e]

end Obligations.Audit.BookFinding
