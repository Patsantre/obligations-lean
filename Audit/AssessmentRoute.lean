import Audit.BoundaryPlan

namespace Obligations.Audit.AssessmentRoute
open AssignedSetoff PostingReady PostingStatement AssignedExecution
open Surety (Moment)
open Discharge (Book Duty)
variable {P I : Type} [DecidableEq P] [DecidableEq I]

def invalid (c : ClaimTransfer.Denominated P I) (basis : Basis P) (n : Setoff.Notice P) :=
  !basis.established || n.declarant != c.chain.base.claim.debtor ||
  n.active.target.debtor != c.chain.base.claim.creditor ||
  n.active.target.creditor != c.chain.base.claim.debtor || n.limit == some 0

def closed (cut : Moment) (balance : Nat) (g : ClaimTransfer.GrantedPart) (d : Duty String P) :=
  balance == 0 && !d.case.ends.any (fun e =>
    e.when == cut && e.part.lo < g.part.hi && g.part.lo < e.part.hi)

def future (cut : Moment) (b : Book String P) (basis : Basis P) (n : Setoff.Notice P) :=
  ∃ k, b.findDuty n.active.target = .ok k ∧
    k.case.schedule.opens.before basis.arisen = false ∧ cut.before k.case.schedule.opens = true

def skip (c : ClaimTransfer.Denominated P I) (b : Book String P) (basis : Basis P)
    (n : Setoff.Notice P) (cut : Moment) (holder : P) (balance : Nat)
    (g : Option ClaimTransfer.GrantedPart) (d : Duty String P) :=
  g = none ∨ n.recipient ≠ holder ∨ invalid c basis n = true ∨
    (∃ grant, g = some grant ∧ closed cut balance grant d = true) ∨ future cut b basis n

set_option maxHeartbeats 4500000 in
theorem idle (c : ClaimTransfer.Denominated P I) (b : Book String P)
    (basis : Basis P) (n : Setoff.Notice P) (cut : Moment)
    (delivery : n.delivered = some cut) (ok : AssessmentReady.compatible c b basis n)
    (s) (state : c.chain.atTime cut = .ok s)
    (g d) (snap : c.snapshot cut = .ok (g,d))
    (stop : skip c b basis n cut s.account.holder s.account.holderBalance g d) :
    ∃ r : Result P, r.ledger = initialLedger {b with duties := d :: b.duties} n cut ∧
      ∀ reading awareness scope, assessOn c b basis n reading awareness scope = .ok (some r) := by
  let book := {b with duties := d :: b.duties}
  let base := Setoff.sourceBook book [n.id]
  let ledger : Setoff.Result P := ⟨cut,(Setoff.sourceBook base []).throughDate cut,[]⟩
  have within : ledger.applied n.id ≤ s.account.holderBalance := Nat.zero_le _
  refine ⟨⟨n,basis,c.chain.base.claim.creditor,c.chain.base.proposal.id,s.account.holder,
    s.account.retained,s.account.holderBalance,ledger,within⟩,rfl,?_⟩
  intro reading awareness scope
  obtain ⟨cash,money,target,term,subject,counter,collision⟩ := ok
  unfold priceCollision at collision
  rw [assessAt_eq _ _ _ _ _ _ _ cut delivery]
  unfold assessAt
  obtain ⟨unit,eq⟩ : ∃ unit, c.price.subject = .money unit := by
    cases h : c.price.subject <;> simp [h] at money ⊢
  simp only [cash,eq,target,term,subject,counter,beq_self_eq_true,bne_self_eq_false,
    Bool.not_true,Bool.false_or,collision,Bool.false_eq_true,dif_neg,not_false_eq_true]
  rw [AssessmentReady.cert_ok _ _ _ s (by rw [state]; rfl)]
  simp only [bind,Except.bind]
  rw [AssessmentReady.cert_ok _ _ _ (g,d) (by rw [snap]; rfl)]
  simp only [Except.bind]
  rw [AssessmentReady.cert_ok _ _ _ ledger (by rfl)]
  simp only [Except.bind,dif_pos within]
  cases g with
  | none => rfl
  | some part =>
    by_cases addr : n.recipient = s.account.holder
    · simp only [dif_pos addr]
      cases bad : invalid c basis n with
      | true =>
        unfold invalid at bad
        simp only [if_pos bad,Except.bind]
        rfl
      | false =>
        have later := ((stop.resolve_left (by simp)).resolve_left (fun h => h addr)).resolve_left
          (by simp [bad])
        unfold invalid at bad
        simp only [bad,Bool.false_eq_true,if_false]
        cases exhausted : closed cut s.account.holderBalance part d with
        | true =>
          unfold closed at exhausted
          simp only [if_pos exhausted,Except.bind]
          rfl
        | false =>
          obtain ⟨k,find,order,opens⟩ := later.resolve_left (by simp [exhausted])
          unfold closed at exhausted
          simp only [exhausted,Bool.false_eq_true,if_false]
          rw [AssessmentReady.cert_ok _ _ _ k (by rw [find]; rfl)]
          simp only [Except.bind,order,opens,Bool.false_eq_true,if_false,if_true]
          rfl
    · simp only [dif_neg addr,Except.bind]
      rfl

end Obligations.Audit.AssessmentRoute
