import Audit.SetoffAmountConsistency
import Audit.ClaimTransferConsistency

namespace Obligations.Audit.AssignedOpeningBalance
open Consistency ClaimTransfer AssignedSetoff

/-- Объём и покупатель в представлении первой уступки берутся из того
же договора, по которому рассмотрено заявление о зачёте. -/
def opening (c : Case P) (amount : Nat) (cut : Surety.Moment) :
    Assessment (ClaimTransferConsistency.History String P Setoff.Subject) Unit :=
  let f := c.chain.base
  ⟨⟨f.claim,f.proposal.id,f.proposal.move.toParty,f.proposal.move.effective,amount,[]⟩,cut,cut,()⟩

theorem joint [DecidableEq P] (c : Case P) (other : Discharge.Book String P)
    (basis : Basis P) (n : Setoff.Notice P) (reading : Reading) (awareness) (earlyScope)
    (r : AssignedSetoff.Result P) (cut : Surety.Moment) (amount : Nat)
    (delivered : n.delivered = some cut) (run : assess c other basis n reading awareness earlyScope = .ok (some r))
    (valid : ClaimTransferConsistency.model.admissible (opening c amount cut))
    (single : c.chain.subsequent = []) (noCash : c.chain.base.paymentRows cut = .ok [])
    (opened : cut.before c.chain.base.opening = false)
    (included : c.chain.base.includesMove c.chain.base.proposal.move.effective = true)
    (complete : c.chain.base.completeThrough.before cut = false)
    (deal : let f := c.chain.base
      f.proposal = {id := f.proposal.id,move := ⟨f.claim.id,f.claim.debtor,f.claim.creditor,
        f.proposal.move.toParty,f.proposal.move.effective⟩,route := .agreement true true})
    (terms : c.chain.base.terms = {}) (scope : c.chain.base.scope = {principal := .amount amount}) :
    ∃ prior : ClaimTransferConsistency.Result P,
      Composition.Witness ClaimTransferConsistency.model (opening c amount cut) prior ∧
      Composition.Witness (SetoffAmountConsistency.model P) ⟨r,cut,cut,()⟩
        (r.ledger.applied n.id,r.holderRemaining) ∧ prior.holder = r.holder ∧
      prior.retainedLeft = r.retained ∧ prior.holderLeft = r.holderRemaining + r.ledger.applied n.id := by
  obtain ⟨t,state,date,snapshot,id,_,_,_,holder,retained,share⟩ :=
    assessed_account c other basis n reading awareness earlyScope r run
  cases Option.some.inj (date.symm.trans delivered)
  have read := c.chain.single_account cut single noCash opened included complete valid.2
  rw [snapshot] at read
  have w := ClaimTransferConsistency.move_witness (opening c amount cut) valid rfl c.chain.base
    rfl deal terms scope state.account read.symm
  obtain ⟨u,_,time,_,_,_,balance,_⟩ :=
    SetoffAmountConsistency.assessed_balance c other basis n reading awareness earlyScope r run
  cases Option.some.inj (time.symm.trans date)
  have enough := r.withinShare
  change r.ledger.applied r.notice.id ≤ r.holderBefore at enough
  refine ⟨_,w,balance,holder.symm,retained.symm,?_⟩
  change state.account.holderBalance = r.holderBefore - r.ledger.applied r.notice.id + r.ledger.applied n.id
  rw [id] at enough ⊢
  omega

end Obligations.Audit.AssignedOpeningBalance
