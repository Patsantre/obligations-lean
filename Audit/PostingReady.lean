import Audit.BoundaryExact

namespace Obligations.Audit.PostingReady
open AssignedSetoff BoundaryAgreement
open Surety (Moment)
open Discharge (Book Duty)
open Subsidiary (Portion)
variable {P I : Type}

private theorem bindOk {α β : Type} (x : α) (k : α → Except Issue β) :
    (Except.ok x >>= k) = k x := rfl

def matchesLedger (l : Setoff.Result P) (x : Except Issue (Option (Result P))) :=
  ∃ r, x = .ok (some r) ∧ r.ledger = l

private theorem finish {p : Setoff.Result P → Prop} {q : Result P → Prop}
    (f : Trial P) (d : ClaimTransfer.Defences.NoticeDates) (n : Setoff.Notice P) (scope : EarlyScope)
    (l : Setoff.Result P) (bound : Prop)
    (proof : ∀ m : Setoff.Notice P, (m = n ∨ m = {n with activeEarlyByLaw := none}) →
      ∀ t v, f m t = .ok v → p v)
    (k : {v // p v} → Except Issue (Option {r // q r}))
    (done : ∀ a, matchesLedger l ((k a).map (Option.map Subtype.val)) ↔ a.val = l ∧ bound) :
    matchesLedger l (((chooseEarly n scope (fun m variant =>
      compareDates d (fun t => certified (f m t) p (proof m variant t))) >>= k)).map (Option.map Subtype.val)) ↔
      ready f d n scope l ∧ bound := by
  constructor
  · intro run
    cases h : chooseEarly n scope (fun m variant =>
        compareDates d (fun t => certified (f m t) p (proof m variant t))) with
    | error => simp [h,matchesLedger,bind,Except.bind,Except.map] at run
    | ok a =>
      rw [h,bindOk] at run
      obtain ⟨eq,b⟩ := (done a).mp run
      exact ⟨eq ▸ reflectChoice f d n scope proof a h,b⟩
  · rintro ⟨ok,b⟩
    obtain ⟨h,run⟩ := liftChoice f d n scope l ok proof
    rw [run,bindOk]
    exact (done _).mpr ⟨rfl,b⟩

variable [DecidableEq P] [DecidableEq I]

def initialLedger (book : Book String P) (n : Setoff.Notice P) (cut : Moment) : Setoff.Result P :=
  let base := Setoff.sourceBook book [n.id]
  ⟨cut,(Setoff.sourceBook base []).throughDate cut,[]⟩

def trials (book : Book String P) (holder : P) (n : Setoff.Notice P) (asked assigned : Portion)
    (reading : Reading) (counter : Duty String P) (basis cut : Moment) : Trial P :=
  fun m => postAtBoundary book holder (initialLedger book n cut) asked assigned reading m counter basis cut

set_option maxHeartbeats 4500000 in
theorem assess (c : ClaimTransfer.Denominated P I) (b : Book String P)
    (basis : Basis P) (n : Setoff.Notice P) (reading : Reading) (awareness) (scope : EarlyScope)
    (cut : Moment) (delivery : n.delivered = some cut) (ok : AssessmentReady.compatible c b basis n)
    (s) (state : c.chain.atTime cut = .ok s)
    (g d) (snap : c.snapshot cut = .ok (some g,d))
    (addr : n.recipient = s.account.holder)
    (valid : (!basis.established || n.declarant != c.chain.base.claim.debtor ||
       n.active.target.debtor != c.chain.base.claim.creditor ||
       n.active.target.creditor != c.chain.base.claim.debtor || n.limit == some 0) = false)
    (live : (s.account.holderBalance == 0 && !d.case.ends.any (fun e =>
          e.when == cut && e.part.lo < g.part.hi && g.part.lo < e.part.hi)) = false)
    (counter) (find : b.findDuty n.active.target = .ok counter)
    (order : counter.case.schedule.opens.before basis.arisen = false)
    (opened : cut.before counter.case.schedule.opens = false)
    (asked range) (active : counter.range n.active.extent = .ok asked)
    (passive : d.range n.passive.extent = .ok range)
    (dates) (calendar : ClaimTransfer.Defences.originalNoticeDates c.chain cut {awareness} = .ok dates)
    (l : Setoff.Result P)
    : matchesLedger l (assessOn c b basis n reading awareness scope) ↔
      ready (trials {b with duties := d :: b.duties} s.account.holder n asked
        (AssignedSetoff.intersect g.part range) reading counter basis.arisen cut) dates n scope l ∧
      l.applied n.id ≤ s.account.holderBalance := by
  obtain ⟨cash,money,target,term,subject,identity,collision⟩ := ok
  unfold priceCollision at collision
  rw [assessAt_eq _ _ _ _ _ _ _ cut delivery]
  unfold assessAt
  obtain ⟨unit,eq⟩ : ∃ unit, c.price.subject = .money unit := by
    cases h : c.price.subject <;> simp [h] at money ⊢
  simp only [cash,eq,target,term,subject,identity,beq_self_eq_true,bne_self_eq_false,
    Bool.not_true,Bool.false_or,collision,Bool.false_eq_true,dif_neg,not_false_eq_true]
  rw [AssessmentReady.cert_ok _ _ _ s (by rw [state]; rfl),bindOk]
  rw [AssessmentReady.cert_ok _ _ _ (some g,d) (by rw [snap]; rfl),bindOk]
  rw [AssessmentReady.cert_ok _ _ _ (initialLedger {b with duties := d :: b.duties} n cut) (by rfl),bindOk]
  simp only [dif_pos addr,valid,live,Bool.false_eq_true,if_false]
  rw [AssessmentReady.cert_ok _ _ _ counter (by rw [find]; rfl),bindOk]
  simp only [order,opened,Bool.false_eq_true,if_false,active,passive,calendar,Except.mapError,bindOk]
  apply finish
  intro a
  by_cases within : a.val.applied n.id ≤ s.account.holderBalance
  · simp only [dif_pos within,bindOk]
    simp [matchesLedger,pure,Except.pure,Except.map]
    exact fun eq => eq ▸ within
  · simp only [dif_neg within]
    simp [matchesLedger,bind,Except.bind,Except.map]
    exact fun eq => eq ▸ Nat.lt_of_not_ge within

end Obligations.Audit.PostingReady
