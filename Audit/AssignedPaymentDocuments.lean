import Audit.AssignedPaymentRecovery

namespace Obligations.Audit.AssignedPaymentDocuments
open Consistency ClaimTransfer AssignedSetoff AssignedPaymentBalance AssignedPaymentRecovery

/-- Только прямо указанное назначение платежа после перехода. Остальные
операции не устанавливают нижних границ этим способом. -/
def designated (effective : Surety.Moment) (rows : List (Entry K (Posting K P I))) : Nat × Nat :=
  match rows with
  | [] => (0,0)
  | row :: rest =>
    let totals := designated effective rest
    match row.event with
    | .payAllocated payment old =>
      if row.time.before effective then totals
      else (totals.1 + (payment.quantity-old),totals.2 + old)
    | _ => totals

def bounds (b s x y e : Nat) (docs : Nat × Nat) :=
  (max (docs.1 - (b-x)) (if 0 < y then e else 0),
   min (e - (docs.2 - (s-y))) (if 0 < x then 0 else e))

/-- Интервал учитывает нижние границы по обеим долям. При заведомо
чрезмерной сумме по доле цедента вычитание в Nat требует отдельной проверки. -/
theorem interval_exact (b s x y e : Nat) (docs p : Nat × Nat) :
    (fits b s x y e p ∧ docs.1 ≤ p.1 ∧ docs.2 ≤ p.2) ↔
      x ≤ b ∧ y ≤ s ∧ docs.2 ≤ s-y+e ∧ ∃ k,
        (bounds b s x y e docs).1 ≤ k ∧ k ≤ (bounds b s x y e docs).2 ∧
        p = split b s x y e k := by
  rw [fits_exact]
  have arith (k : Nat) :
      (k ≤ e ∧ (0 < x → k = 0) ∧ (0 < y → k = e) ∧
        docs.1 ≤ b-x+k ∧ docs.2 ≤ s-y+(e-k)) ↔
      docs.2 ≤ s-y+e ∧ (bounds b s x y e docs).1 ≤ k ∧ k ≤ (bounds b s x y e docs).2 := by
    unfold bounds
    generalize b-x = u
    generalize s-y = v
    by_cases hx : 0 < x <;> by_cases hy : 0 < y <;>
      simp [hx,hy,Nat.max_le,Nat.le_min] <;> constructor <;> intro h <;> omega (config := {splitNatSub := true})
  constructor
  · rintro ⟨⟨xb,ys,k,ke,ax,ay,rfl⟩,dl,dr⟩
    obtain ⟨cap,lo,hi⟩ := (arith k).mp ⟨ke,ax,ay,dl,dr⟩
    exact ⟨xb,ys,cap,k,lo,hi,rfl⟩
  · rintro ⟨xb,ys,cap,k,lo,hi,rfl⟩
    obtain ⟨ke,ax,ay,dl,dr⟩ := (arith k).mpr ⟨cap,lo,hi⟩
    exact ⟨⟨xb,ys,k,ke,ax,ay,rfl⟩,dl,dr⟩

theorem document_witnesses [DecidableEq P] (c : Case P) (other : Discharge.Book String P)
    (basis : Basis P) (n : Setoff.Notice P) (reading : Reading) (awareness) (earlyScope)
    (r : AssignedSetoff.Result P) (cut : Surety.Moment) (amount : Nat)
    (delivery : n.delivered = some cut) (run : assess c other basis n reading awareness earlyScope = .ok (some r))
    (valid : ClaimTransferConsistency.model.admissible (AssignedOpeningBalance.opening c amount cut))
    (ordinary : c.chain.base.claim.character = .ordinary)
    (rows) (book : c.chain.base.paymentRows cut = .ok rows) :
    ∃ state, c.chain.atTime cut = .ok state ∧
      (c.chain.base.paymentRows cut).map (designated c.chain.base.proposal.move.effective) =
        .ok (designated c.chain.base.proposal.move.effective rows) ∧ ∀ p : Nat × Nat,
      let b := min amount c.chain.base.claim.quantity
      let s := c.chain.base.claim.quantity - b
      let docs := designated c.chain.base.proposal.move.effective rows
      let report : ClaimTransferConsistency.Result P :=
        ⟨r.holder,r.holderRemaining+r.ledger.applied n.id,r.retained,state.account.otherUnapplied,state.account.discharged⟩
      (Composition.Witness ClaimTransferConsistency.model (statement c amount cut p.1 p.2) report ∧
        Composition.Witness (SetoffAmountConsistency.model P) ⟨r,cut,cut,()⟩ (r.ledger.applied n.id,r.holderRemaining) ∧
        docs.1 ≤ p.1 ∧ docs.2 ≤ p.2) ↔
        r.holder = c.chain.base.proposal.move.toParty ∧
        r.holderBefore ≤ b ∧ r.retained ≤ s ∧ docs.2 ≤ s-r.retained+state.account.otherUnapplied ∧
        ∃ k, let limits := bounds b s r.holderBefore r.retained state.account.otherUnapplied docs
             limits.1 ≤ k ∧ k ≤ limits.2 ∧ p = split b s r.holderBefore r.retained state.account.otherUnapplied k := by
  obtain ⟨t,state,date,snapshot,_⟩ := assessed_account c other basis n reading awareness earlyScope r run
  cases Option.some.inj (date.symm.trans delivery)
  refine ⟨state,snapshot,by rw [book]; rfl,?_⟩
  intro p
  obtain ⟨v,read,h⟩ := reconcile c other basis n reading awareness earlyScope r cut amount p.1 p.2 delivery run valid ordinary
  cases Except.ok.inj (read.symm.trans snapshot)
  dsimp only
  rw [← interval_exact]
  constructor
  · rintro ⟨w,z,dl,dr⟩
    obtain ⟨owner,rest⟩ := h.mp ⟨w,z⟩
    exact ⟨owner,rest,dl,dr⟩
  · rintro ⟨owner,rest,dl,dr⟩
    obtain ⟨w,z⟩ := h.mpr ⟨owner,rest⟩
    exact ⟨w,z,dl,dr⟩

private def document (key : String) (day amount old : Nat) : Entry String (Posting String String String) :=
  ⟨"право",key,⟨day,0⟩,.payAllocated ⟨"должник","кредитор","рубль",amount,false⟩ old⟩

example :
    let row := document "поступление" 8 104 42
    let rows := [document "до уступки" 3 12 0,row,row,document "позднее" 15 1 1]
    (rowsThrough "право" ⟨1,0⟩ ⟨10,0⟩ rows).map (designated ⟨5,0⟩) = .ok (62,42) ∧
      bounds 60 40 0 0 5 (62,42) = (2,3) ∧ bounds 60 40 0 0 5 (62,43) = (2,2) := by
  exact ⟨rfl,rfl,rfl⟩

end Obligations.Audit.AssignedPaymentDocuments
