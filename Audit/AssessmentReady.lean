import Obligations.AssignedSetoff

namespace Obligations.Audit.AssessmentReady
open AssignedSetoff
open Surety (Moment)
variable {P : Type} {p : Setoff.Result P → Prop}

theorem dates (d : ClaimTransfer.Defences.NoticeDates)
    (f : Option Moment → Except Issue {l // p l}) (a : {l // p l})
    (actual : f d.certain = .ok a)
    (other : d.earliestPossible ≠ d.certain →
      ∃ b, f d.earliestPossible = .ok b ∧ b.val.entries = a.val.entries) :
    compareDates d f = .ok a := by
  by_cases same : d.earliestPossible = d.certain
  · simp [compareDates,actual,same,bind,Except.bind,pure,Except.pure]
  obtain ⟨b,run,eq⟩ := other same
  simp [compareDates,actual,same,run,eq,bind,Except.bind,pure,Except.pure]

theorem unresolved (n : Setoff.Notice P)
    (f : (m : Setoff.Notice P) →
      (m = n ∨ m = {n with activeEarlyByLaw := none}) → Except Issue {l // p l})
    (a : {l // p l}) (full : f n (.inl rfl) = .ok a)
    (ordinary : n.activeEarlyByLaw ≠ none →
      ∃ b, f {n with activeEarlyByLaw := none} (.inr rfl) = .ok b ∧ b.val.entries = a.val.entries) :
    chooseEarly n .unresolved f = .ok a := by
  cases h : n.activeEarlyByLaw with
  | none => simp [chooseEarly,h,full]
  | some t =>
    obtain ⟨b,run,eq⟩ := ordinary (by simp [h])
    simp [chooseEarly,h,full,run,eq,pure,Except.pure]

theorem cert_ok {α : Type} (x : Except Issue α) (q : α → Prop)
    (proof : ∀ v, x = .ok v → q v) (y : α) (h : x = .ok y) :
    certified x q proof = .ok ⟨y,proof y h⟩ := by cases h; rfl

variable {I : Type} [DecidableEq P] [DecidableEq I]

def compatible (c : ClaimTransfer.Denominated P I) (b : Discharge.Book String P)
    (basis : Basis P) (n : Setoff.Notice P) :=
  c.chain.base.claim.monetary = true ∧ (c.price.subject matches .money _) = true ∧
  n.passive.target = c.price.target ∧ n.passive.term = c.price.term ∧
  n.passive.subject = c.price.subject ∧ basis.counter = n.active.target ∧
  priceCollision b c.price.target = false

set_option maxHeartbeats 1500000 in
/-- При отсутствии уступленной части, неверном адресате или отказе на этапе
проверки основания, сторон и лимита один результат подходит для всех трактовок. -/
theorem unchanged (c : ClaimTransfer.Denominated P I) (b : Discharge.Book String P)
    (basis : Basis P) (n : Setoff.Notice P)
    (cut : Moment) (delivery : n.delivered = some cut) (ok : compatible c b basis n)
    (s) (state : c.chain.atTime cut = .ok s)
    (g d) (snap : c.snapshot cut = .ok (g,d))
    (skip : g = none ∨ n.recipient ≠ s.account.holder ∨
      (!basis.established || n.declarant != c.chain.base.claim.debtor ||
       n.active.target.debtor != c.chain.base.claim.creditor ||
       n.active.target.creditor != c.chain.base.claim.debtor || n.limit == some 0) = true) :
    ∃ r : Result P, r.ledger.entries = [] ∧ ∀ reading awareness scope,
      assessOn c b basis n reading awareness scope = .ok (some r) := by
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
  rw [cert_ok _ _ _ s (by rw [state]; rfl)]
  simp only [bind,Except.bind]
  rw [cert_ok _ _ _ (g,d) (by rw [snap]; rfl)]
  simp only [Except.bind]
  rw [cert_ok _ _ _ ledger (by rfl)]
  simp only [Except.bind,dif_pos within]
  cases g with
  | none => rfl
  | some part =>
    by_cases addr : n.recipient = s.account.holder
    · have bad := (skip.resolve_left (by simp)).resolve_left (fun h => h addr)
      simp only [dif_pos addr,if_pos bad,Except.bind]
      rfl
    · simp only [dif_neg addr,Except.bind]
      rfl

end Obligations.Audit.AssessmentReady
