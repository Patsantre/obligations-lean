import Audit.AssignedPaymentBalance

namespace Obligations.Audit.AssignedPaymentRecovery
open Consistency ClaimTransfer AssignedSetoff AssignedPaymentBalance

def fits (buyer old buyerLeft oldLeft excess : Nat) (p : Nat × Nat) :=
  buyerLeft = buyer - p.1 ∧ oldLeft = old - p.2 ∧ excess = (p.1 - buyer) + (p.2 - old)

/-- Параметр k обозначает часть нераспределённого излишка, отнесённую
к платежам по доле приобретателя. -/
def split (buyer old buyerLeft oldLeft excess k : Nat) : Nat × Nat :=
  (buyer - buyerLeft + k,old - oldLeft + (excess - k))

theorem fits_exact (b s x y e : Nat) (p : Nat × Nat) :
    fits b s x y e p ↔ x ≤ b ∧ y ≤ s ∧ ∃ k, k ≤ e ∧
      (0 < x → k = 0) ∧ (0 < y → k = e) ∧ p = split b s x y e k := by
  rcases p with ⟨l,r⟩
  simp only [fits,split,Prod.mk.injEq]
  constructor
  · rintro ⟨hx,hy,he⟩
    exact ⟨by omega,by omega,l-b,by omega,by omega,by omega,by omega,by omega⟩
  · rintro ⟨xb,ys,k,ke,hx,hy,left,right⟩
    exact ⟨by omega,by omega,by omega⟩

theorem exists_iff (b s x y e : Nat) :
    (∃ p, fits b s x y e p) ↔ x ≤ b ∧ y ≤ s ∧ (e = 0 ∨ x = 0 ∨ y = 0) := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨xb,ys,k,_,hx,hy,_⟩ := (fits_exact ..).mp h
    exact ⟨xb,ys,by omega⟩
  · rintro ⟨xb,ys,ok⟩
    let k := if x = 0 then e else 0
    exact ⟨_,(fits_exact ..).mpr ⟨xb,ys,k,by simp [k]; split <;> omega,
      by simp [k]; omega,by simp [k]; omega,rfl⟩⟩

theorem unique_iff (b s x y e : Nat) (existsPair : ∃ p, fits b s x y e p) :
    (∀ p q, fits b s x y e p → fits b s x y e q → p = q) ↔ e = 0 ∨ 0 < x ∨ 0 < y := by
  obtain ⟨xb,ys,_⟩ := (exists_iff ..).mp existsPair
  constructor
  · intro all
    by_cases zero : e = 0
    · exact Or.inl zero
    by_cases hx : 0 < x
    · exact Or.inr (Or.inl hx)
    by_cases hy : 0 < y
    · exact Or.inr (Or.inr hy)
    have h (k : Nat) (le : k ≤ e) : fits b s x y e (split b s x y e k) :=
      (fits_exact ..).mpr ⟨xb,ys,k,le,by omega,by omega,rfl⟩
    have same := congrArg Prod.fst (all _ _ (h 0 (Nat.zero_le _)) (h e (Nat.le_refl _)))
    simp only [split,Nat.add_zero] at same
    omega
  · intro condition p q hp hq
    obtain ⟨_,_,k,ke,hx,hy,rfl⟩ := (fits_exact ..).mp hp
    obtain ⟨_,_,j,je,hx',hy',rfl⟩ := (fits_exact ..).mp hq
    have : k = j := by omega
    rw [this]

/-- Когда обе доли исчерпаны, допустимым назначениям взаимно однозначно
соответствуют целые числа от нуля до общей переплаты включительно. -/
def closedStatements (b s e : Nat) : Fin (e+1) → {p // fits b s 0 0 e p} :=
  fun k => ⟨split b s 0 0 e k.val,(fits_exact ..).mpr
    ⟨Nat.zero_le _,Nat.zero_le _,k.val,by omega,by omega,by omega,rfl⟩⟩

theorem closed_bijection (b s e : Nat) :
    (∀ i j, closedStatements b s e i = closedStatements b s e j → i = j) ∧
    ∀ p, ∃ i, closedStatements b s e i = p := by
  constructor
  · intro i j eq
    have same := congrArg (fun p : {p // fits b s 0 0 e p} => p.val.1) eq
    change b - 0 + i.val = b - 0 + j.val at same
    exact Fin.ext (Nat.add_left_cancel same)
  · rintro ⟨p,h⟩
    obtain ⟨_,_,k,ke,_,_,hp⟩ := (fits_exact ..).mp h
    subst p
    exact ⟨⟨k,by omega⟩,rfl⟩

/-- Одно чтение дела задаёт все совместимые ведомости, включая варианты
при неизвестном назначении переплаты. -/
theorem witnesses [DecidableEq P] (c : Case P) (other : Discharge.Book String P)
    (basis : Basis P) (n : Setoff.Notice P) (reading : Reading) (awareness) (earlyScope)
    (r : AssignedSetoff.Result P) (cut : Surety.Moment) (amount : Nat)
    (delivery : n.delivered = some cut) (run : assess c other basis n reading awareness earlyScope = .ok (some r))
    (valid : ClaimTransferConsistency.model.admissible (AssignedOpeningBalance.opening c amount cut))
    (ordinary : c.chain.base.claim.character = .ordinary) :
    ∃ state, c.chain.atTime cut = .ok state ∧ ∀ p : Nat × Nat,
      let bought := min amount c.chain.base.claim.quantity
      let old := c.chain.base.claim.quantity - bought
      let report : ClaimTransferConsistency.Result P :=
        ⟨r.holder,r.holderRemaining + r.ledger.applied n.id,r.retained,state.account.otherUnapplied,state.account.discharged⟩
      (Composition.Witness ClaimTransferConsistency.model (statement c amount cut p.1 p.2) report ∧
        Composition.Witness (SetoffAmountConsistency.model P) ⟨r,cut,cut,()⟩ (r.ledger.applied n.id,r.holderRemaining)
       ↔ r.holder = c.chain.base.proposal.move.toParty ∧
         r.holderBefore ≤ bought ∧ r.retained ≤ old ∧ ∃ k, k ≤ state.account.otherUnapplied ∧
           (0 < r.holderBefore → k = 0) ∧ (0 < r.retained → k = state.account.otherUnapplied) ∧
           p = split bought old r.holderBefore r.retained state.account.otherUnapplied k) := by
  obtain ⟨t,state,when,snapshot,_⟩ := assessed_account c other basis n reading awareness earlyScope r run
  cases Option.some.inj (when.symm.trans delivery)
  refine ⟨state,snapshot,?_⟩
  intro p
  obtain ⟨s,read,h⟩ := reconcile c other basis n reading awareness earlyScope r cut amount p.1 p.2
    delivery run valid ordinary
  cases Except.ok.inj (read.symm.trans snapshot)
  exact h.trans (and_congr_right (fun _ => fits_exact ..))

example : fits 60 40 0 0 5 (62,43) ∧ fits 60 40 0 0 5 (65,40) ∧
    ¬ fits 60 40 0 0 5 (62,44) := by simp [fits]

end Obligations.Audit.AssignedPaymentRecovery
