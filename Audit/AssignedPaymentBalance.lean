import Audit.AssignedOpeningBalance

namespace Obligations.Audit.AssignedPaymentBalance
open Consistency ClaimTransfer AssignedSetoff

/-- Две суммы по назначению платежа в представлении первой уступки.
Сверка учитывает также сумму, которой не погасилась ни одна доля. -/
def statement (c : Case P) (amount : Nat) (cut : Surety.Moment) (buyerCash oldCash : Nat) :=
  let a := AssignedOpeningBalance.opening c amount cut
  {a with history := {a.history with payments := [(false,buyerCash),(true,oldCash)]}}

theorem reconcile [DecidableEq P] (c : Case P) (other : Discharge.Book String P)
    (basis : Basis P) (n : Setoff.Notice P) (reading : Reading) (awareness) (earlyScope)
    (r : AssignedSetoff.Result P) (cut : Surety.Moment) (amount buyerCash oldCash : Nat)
    (delivery : n.delivered = some cut) (run : assess c other basis n reading awareness earlyScope = .ok (some r))
    (valid : ClaimTransferConsistency.model.admissible (statement c amount cut buyerCash oldCash))
    (ordinary : c.chain.base.claim.character = .ordinary) :
    let bought := min amount c.chain.base.claim.quantity
    let retained := c.chain.base.claim.quantity - bought
    ∃ state, c.chain.atTime cut = .ok state ∧
      let report : ClaimTransferConsistency.Result P :=
        ⟨r.holder,r.holderRemaining + r.ledger.applied n.id,r.retained,state.account.otherUnapplied,state.account.discharged⟩
      (Composition.Witness ClaimTransferConsistency.model (statement c amount cut buyerCash oldCash) report ∧
       Composition.Witness (SetoffAmountConsistency.model P) ⟨r,cut,cut,()⟩ (r.ledger.applied n.id,r.holderRemaining)
       ↔ r.holder = c.chain.base.proposal.move.toParty ∧
         r.holderBefore = bought - buyerCash ∧ r.retained = retained - oldCash ∧
         state.account.otherUnapplied = (buyerCash - bought) + (oldCash - retained)) := by
  intro bought retained
  obtain ⟨t,state,date,snapshot,id,_,_,_,_,old,share⟩ :=
    assessed_account c other basis n reading awareness earlyScope r run
  cases Option.some.inj (date.symm.trans delivery)
  obtain ⟨t,_,date,_,_,_,posting,_⟩ :=
    SetoffAmountConsistency.assessed_balance c other basis n reading awareness earlyScope r run
  cases Option.some.inj (date.symm.trans delivery)
  refine ⟨state,snapshot,?_⟩
  intro report
  obtain ⟨v,w⟩ := ClaimTransferConsistency.transfer_realizable _ valid
  have shape := w.1
  change v = (let passes := c.chain.base.claim.character == ClaimTransfer.Character.ordinary
              let main := if passes then (if c.chain.base.claim.character = .ordinary then bought else 0)
                else c.chain.base.claim.quantity
              let rest := c.chain.base.claim.quantity - main
              ⟨if passes then c.chain.base.proposal.move.toParty else c.chain.base.claim.creditor,
                main-(buyerCash+0),rest-(0+(oldCash+0)),(buyerCash+0-main)+(0+(oldCash+0)-rest),
                min (buyerCash+0) main + min (0+(oldCash+0)) rest⟩) at shape
  simp [ordinary] at shape
  have restored : r.holderRemaining + r.ledger.applied n.id = r.holderBefore := by
    have le := r.withinShare
    change r.ledger.applied r.notice.id ≤ _ at le
    unfold AssignedSetoff.Result.holderRemaining AssignedSetoff.Result.applied
    rw [id] at le ⊢
    omega
  have total := state.account.balanced
  have bound := state.account.withinRemaining
  change r.holderBefore = state.account.remaining - state.account.retained at share
  constructor
  · rintro ⟨wr,_⟩
    have eq := wr.1.trans w.1.symm
    rw [shape] at eq
    change ClaimTransferConsistency.Result.mk _ _ _ _ _ = _ at eq
    exact ⟨congrArg ClaimTransferConsistency.Result.holder eq,
      restored ▸ congrArg ClaimTransferConsistency.Result.holderLeft eq,
      congrArg ClaimTransferConsistency.Result.retainedLeft eq,congrArg ClaimTransferConsistency.Result.excess eq⟩
  · rintro ⟨who,hb,rb,ex⟩
    have size : bought ≤ c.chain.base.claim.quantity := Nat.min_le_right ..
    have paid : state.account.discharged = min buyerCash bought + min oldCash retained := by
      dsimp only [retained] at *
      omega
    have eq : report = v := by
      rw [shape]
      simp only [report,restored,who,hb,rb,ex,paid,retained]
    exact ⟨eq ▸ w,posting⟩

end Obligations.Audit.AssignedPaymentBalance
