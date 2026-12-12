import Audit.AssignedPaymentDocuments

namespace Obligations.Audit.AssignedPaymentReview
open Consistency ClaimTransfer AssignedSetoff AssignedPaymentBalance AssignedPaymentRecovery AssignedPaymentDocuments

inductive Verdict where
  | undelivered
  | incompatible
  | interval (baseBuyer baseOld excess lower upper : Nat)
  deriving DecidableEq

def Verdict.admits (v : Verdict) (p : Nat × Nat) : Prop :=
  match v with
  | .interval b s e lo hi => ∃ k, lo ≤ k ∧ k ≤ hi ∧ p = (b+k,s+(e-k))
  | _ => False

def classify (owner : Bool) (b s x y e : Nat) (docs : Nat × Nat) : Verdict :=
  let limits := bounds b s x y e docs
  if owner && x ≤ b && y ≤ s && docs.2 ≤ s-y+e && limits.1 ≤ limits.2 then
    .interval (b-x) (s-y) e limits.1 limits.2
  else .incompatible

theorem classify_exact (owner : Bool) (b s x y e : Nat) (docs p : Nat × Nat) :
    (classify owner b s x y e docs).admits p ↔
      owner = true ∧ fits b s x y e p ∧ docs.1 ≤ p.1 ∧ docs.2 ≤ p.2 := by
  rw [interval_exact]
  dsimp only [classify]
  split <;> rename_i condition <;>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at condition
  · obtain ⟨⟨⟨⟨who,xb⟩,ys⟩,cap⟩,_⟩ := condition
    exact ⟨fun range => ⟨who,xb,ys,cap,range⟩,fun h => h.2.2.2.2⟩
  · constructor
    · exact False.elim
    · rintro ⟨who,xb,ys,cap,k,lo,hi,_⟩
      exact condition ⟨⟨⟨⟨who,xb⟩,ys⟩,cap⟩,Nat.le_trans lo hi⟩

private def finish [DecidableEq P] (c : Case P) (cut : Surety.Moment) (amount : Nat)
    (r : AssignedSetoff.Result P) : Except AssignedSetoff.Issue Verdict := do
  let f := c.chain.base
  let state ← (c.chain.atTime cut).mapError AssignedSetoff.Issue.transfer
  let rows ← (f.paymentRows cut).mapError AssignedSetoff.Issue.transfer
  let bought := min amount f.claim.quantity
  return classify (r.holder == f.proposal.move.toParty) bought (f.claim.quantity-bought)
    r.holderBefore r.retained state.account.otherUnapplied (designated f.proposal.move.effective rows)

private def inputs [DecidableEq P] (c : Case P) (n : Setoff.Notice P) :
    Except AssignedSetoff.Issue (Option (Surety.Moment × Nat)) := do
  let some cut := n.delivered | return none
  let f := c.chain.base
  let .amount amount := f.scope.principal | throw .scope
  let buyer := f.proposal.move.toParty
  if !f.claim.monetary || f.claim.character != .ordinary || buyer == f.claim.creditor ||
      buyer == f.claim.debtor || f.claim.creditor == f.claim.debtor || f.claim.quantity == 0 ||
      amount == 0 || cut.before f.proposal.move.effective then throw .scope
  return some (cut,amount)

/-- Документ о размере уступки, сведения о платежах и расчёт зачёта
читаются из одного дела. Ошибка исходного документа сохраняется. -/
def review [DecidableEq P] (c : Case P) (other : Discharge.Book String P)
    (basis : Basis P) (n : Setoff.Notice P) (reading := Reading.sarbash2016)
    (awareness : List (Defences.Awareness String P) := []) (earlyScope := EarlyScope.unresolved) :
    Except AssignedSetoff.Issue Verdict := do
  let some (cut,amount) ← inputs c n | return .undelivered
  let some r ← assess c other basis n reading awareness earlyScope | throw .scope
  finish c cut amount r

theorem review_exact [DecidableEq P] (c : Case P) (other : Discharge.Book String P)
    (basis : Basis P) (n : Setoff.Notice P) (reading : Reading) (awareness) (earlyScope)
    (r : AssignedSetoff.Result P) (cut : Surety.Moment) (amount : Nat)
    (delivery : n.delivered = some cut) (portion : c.chain.base.scope.principal = .amount amount)
    (valid : ClaimTransferConsistency.model.admissible (AssignedOpeningBalance.opening c amount cut))
    (ordinary : c.chain.base.claim.character = .ordinary)
    (run : assess c other basis n reading awareness earlyScope = .ok (some r))
    (rows) (book : c.chain.base.paymentRows cut = .ok rows) :
    ∃ state verdict, c.chain.atTime cut = .ok state ∧
      review c other basis n reading awareness earlyScope = .ok verdict ∧ ∀ p : Nat × Nat,
      let docs := designated c.chain.base.proposal.move.effective rows
      let report : ClaimTransferConsistency.Result P :=
        ⟨r.holder,r.holderRemaining+r.ledger.applied n.id,r.retained,state.account.otherUnapplied,state.account.discharged⟩
      verdict.admits p ↔ Composition.Witness ClaimTransferConsistency.model (statement c amount cut p.1 p.2) report ∧
        Composition.Witness (SetoffAmountConsistency.model P) ⟨r,cut,cut,()⟩ (r.ledger.applied n.id,r.holderRemaining) ∧
        docs.1 ≤ p.1 ∧ docs.2 ≤ p.2 := by
  obtain ⟨state,snapshot,_,all⟩ := document_witnesses c other basis n reading awareness earlyScope r cut amount
    delivery run valid ordinary rows book
  obtain ⟨⟨money,bc,bd,cd,positive,nonzero⟩,effective⟩ := valid
  dsimp [AssignedOpeningBalance.opening] at money bc bd cd positive nonzero effective
  let bought := min amount c.chain.base.claim.quantity
  refine ⟨state,classify (r.holder == c.chain.base.proposal.move.toParty) bought
    (c.chain.base.claim.quantity-bought) r.holderBefore r.retained state.account.otherUnapplied
    (designated c.chain.base.proposal.move.effective rows),snapshot,?_,?_⟩
  · simp [bought,review,inputs,finish,delivery,portion,money,ordinary,bc,bd,cd,Nat.ne_of_gt positive,Nat.ne_of_gt nonzero,
      effective,run,snapshot,book,bind,Except.bind,pure,Except.pure,Except.mapError]
  · intro p
    dsimp only
    have h := all p
    dsimp only at h
    rw [h,classify_exact,interval_exact]
    simp

/-- При двух завершённых сверках назначение прежних платежей определяется
одной и той же выпиской, даже если трактовки расходятся в сумме зачёта. -/
theorem readings_agree [DecidableEq P] (c : Case P) (other : Discharge.Book String P)
    (basis : Basis P) (n : Setoff.Notice P) (awareness) (earlyScope) (v w : Verdict)
    (book : review c other basis n .sarbash2016 awareness earlyScope = .ok v)
    (later : review c other basis n .plenum54 awareness earlyScope = .ok w) : v = w := by
  unfold review at book later
  cases init : inputs c n with
  | error => simp [init,bind,Except.bind] at book
  | ok pair => cases pair with
    | none =>
      simp [init,bind,Except.bind,pure,Except.pure] at book later
      exact book.symm.trans later
    | some data =>
      obtain ⟨cut,amount⟩ := data
      simp only [init,bind,Except.bind] at book later
      cases s : assess c other basis n .sarbash2016 awareness earlyScope with
      | error => simp [s,bind,Except.bind] at book
      | ok sr => cases sr with
        | none => simp [s,bind,Except.bind,throw,MonadExceptOf.throw] at book
        | some first =>
          cases p : assess c other basis n .plenum54 awareness earlyScope with
          | error => simp [p,bind,Except.bind] at later
          | ok pr => cases pr with
            | none => simp [p,bind,Except.bind,throw,MonadExceptOf.throw] at later
            | some second =>
              obtain ⟨owner,retained,share,_⟩ := SetoffAmountConsistency.readings_balance c other basis n
                awareness earlyScope first second s p
              simp [s,bind,Except.bind,finish,owner,retained,share] at book
              simp [p,bind,Except.bind,finish] at later
              exact Except.ok.inj (book.symm.trans later)

/-- Самостоятельная сверка прежних платежей на дату получения заявления.
Сведения об условиях зачёта для неё не требуются. -/
def priorReview [DecidableEq P] (c : Case P) (n : Setoff.Notice P) : Except AssignedSetoff.Issue Verdict := do
  let some (cut,amount) ← inputs c n | return .undelivered
  let f := c.chain.base
  let state ← (c.chain.atTime cut).mapError AssignedSetoff.Issue.transfer
  let rows ← (f.paymentRows cut).mapError AssignedSetoff.Issue.transfer
  let a := state.account
  let bought := min amount f.claim.quantity
  return classify (a.holder == f.proposal.move.toParty) bought (f.claim.quantity-bought)
    a.holderBalance a.retained a.otherUnapplied (designated f.proposal.move.effective rows)

theorem prior_agrees [DecidableEq P] (c : Case P) (other : Discharge.Book String P)
    (basis : Basis P) (n : Setoff.Notice P) (reading : Reading) (awareness) (earlyScope)
    (r : AssignedSetoff.Result P)
    (run : assess c other basis n reading awareness earlyScope = .ok (some r)) :
    review c other basis n reading awareness earlyScope = priorReview c n := by
  obtain ⟨cut,state,delivery,snapshot,_,_,_,_,owner,retained,share⟩ :=
    assessed_account c other basis n reading awareness earlyScope r run
  unfold review priorReview
  cases h : inputs c n with
  | error => simp [h,bind,Except.bind]
  | ok pair => cases pair with
    | none => simp [h,bind,Except.bind]
    | some data =>
      obtain ⟨t,amount⟩ := data
      have stamp : cut = t := by
        unfold inputs at h
        simp only [delivery] at h
        split at h <;> try contradiction
        split at h <;> try contradiction
        exact congrArg Prod.fst (Option.some.inj (Except.ok.inj h))
      subst t
      simp [h,run,finish,snapshot,owner,retained,share,bind,Except.bind,Except.mapError]

theorem prior_exact [DecidableEq P] (c : Case P) (n : Setoff.Notice P) (cut : Surety.Moment) (amount : Nat)
    (delivery : n.delivered = some cut) (portion : c.chain.base.scope.principal = .amount amount)
    (valid : ClaimTransferConsistency.model.admissible (AssignedOpeningBalance.opening c amount cut))
    (ordinary : c.chain.base.claim.character = .ordinary)
    (state) (snapshot : c.chain.atTime cut = .ok state) (rows) (book : c.chain.base.paymentRows cut = .ok rows) :
    ∃ verdict, priorReview c n = .ok verdict ∧ ∀ p : Nat × Nat,
      let a := state.account
      let report : ClaimTransferConsistency.Result P :=
        ⟨a.holder,a.holderBalance,a.retained,a.otherUnapplied,a.discharged⟩
      let docs := designated c.chain.base.proposal.move.effective rows
      verdict.admits p ↔ Composition.Witness ClaimTransferConsistency.model (statement c amount cut p.1 p.2) report ∧
        docs.1 ≤ p.1 ∧ docs.2 ≤ p.2 := by
  let a := state.account
  let b := min amount c.chain.base.claim.quantity
  let old := c.chain.base.claim.quantity - b
  let docs := designated c.chain.base.proposal.move.effective rows
  refine ⟨classify (a.holder == c.chain.base.proposal.move.toParty) b old a.holderBalance a.retained a.otherUnapplied docs,?_,?_⟩
  · obtain ⟨⟨money,bc,bd,cd,pos,amt⟩,eff⟩ := valid
    dsimp [AssignedOpeningBalance.opening] at money bc bd cd pos amt eff
    simp [priorReview,inputs,delivery,portion,money,ordinary,bc,bd,cd,Nat.ne_of_gt pos,Nat.ne_of_gt amt,
      eff,book,snapshot,a,b,docs,old,bind,Except.bind,pure,Except.pure,Except.mapError]
  · intro p
    dsimp only
    rw [classify_exact]
    obtain ⟨q,w⟩ := ClaimTransferConsistency.transfer_realizable (statement c amount cut p.1 p.2) valid
    have expected := w.1
    change q = (let passes := c.chain.base.claim.character == ClaimTransfer.Character.ordinary
                let main := if passes then (if c.chain.base.claim.character = .ordinary then b else 0)
                  else c.chain.base.claim.quantity
                let rest := c.chain.base.claim.quantity - main
                ⟨if passes then c.chain.base.proposal.move.toParty else c.chain.base.claim.creditor,
                  main-(p.1+0),rest-(0+(p.2+0)),(p.1+0-main)+(0+(p.2+0)-rest),
                  min (p.1+0) main + min (0+(p.2+0)) rest⟩) at expected
    simp only [ordinary,beq_self_eq_true,if_true,Nat.zero_add,Nat.add_zero] at expected
    constructor
    · rintro ⟨who,⟨buyer,retained,ex⟩,dl,dr⟩
      have total := a.balanced
      have within := a.withinRemaining
      have size : b ≤ c.chain.base.claim.quantity := Nat.min_le_right ..
      have paid : a.discharged = min p.1 b + min p.2 old := by
        change a.remaining-a.retained = _ at buyer
        dsimp only [old] at *
        omega
      have owner := of_decide_eq_true who
      have eq : ClaimTransferConsistency.Result.mk a.holder a.holderBalance a.retained a.otherUnapplied a.discharged = q := by
        rw [expected,owner,buyer,retained,ex,paid]
      exact ⟨eq ▸ w,dl,dr⟩
    · rintro ⟨witness,dl,dr⟩
      have eq := witness.1.trans w.1.symm
      rw [expected] at eq
      exact ⟨by simpa using congrArg ClaimTransferConsistency.Result.holder eq,
        ⟨congrArg ClaimTransferConsistency.Result.holderLeft eq,congrArg ClaimTransferConsistency.Result.retainedLeft eq,
          congrArg ClaimTransferConsistency.Result.excess eq⟩,dl,dr⟩

end Obligations.Audit.AssignedPaymentReview
