import Audit.BookDepositCutsStamp
namespace Obligations.Audit.BookDepositCuts
open Deposit BookLodging BookLodgeTrace SubstitutePerformance
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {v : Venue} {day n face : Nat}

def seen (xs : Rows) (now : Nat) (e : Event) :=
  xs.any fun z => decide (z.1 ≤ now ∧ z.2 = e)

variable (f : File) (q : Cash f.venue f.lodged) (h : calculate f = some q) (now : Nat)


theorem visible (e : Event) (p : movement e) :
    seen f.events now e = true ↔ ∃ k, stamp q = some (k,e) ∧ k ≤ now := by
  rw [seen,List.any_eq_true]
  simp only [decide_eq_true_eq,(exactLog f q h).2 _ _ p]
  constructor
  · rintro ⟨⟨k,b⟩,m,w,e'⟩
    exact ⟨k,by change b = e at e'; subst b; exact m,w⟩
  rintro ⟨k,m,w⟩
  exact ⟨(k,e),m,w,rfl⟩

theorem exclusive (a b : Nat)
    (x : seen f.events a .payCreditor = true)
    (y : seen f.events b .refundDebtor = true) : False := by
  obtain ⟨k,u,_⟩ := (visible f q h a _ (.inl rfl)).mp x
  obtain ⟨l,v,_⟩ := (visible f q h b _ (.inr rfl)).mp y
  rw [u] at v
  cases v

def amount (file : File) (t : Nat) :=
  if file.lodged ≤ t ∧ seen file.events t .refundDebtor ≠ true then file.principal else 0

theorem credit : q.credited now = amount f now := by
  have r := visible f q h now .refundDebtor (.inr rfl)
  simp only [amount,← (exactLog f q h).1]
  cases w : q.phase <;>
    simp [stamp,w] at r <;> simp [Entry.credited,Entry.outcome,DepositOutcome.creditVisible,w,Ne,r]

theorem receipt (opening : SolidaryCreditors.External n face)
    (within : q.principal ≤ opening.remaining) (i : Fin n) :
    q.groupPosition opening within now i =
      (opening.remaining - amount f now,
        if seen f.events now .payCreditor then some ⟨i,f.principal⟩ else none) := by
  have r := visible f q h now .payCreditor (.inl rfl)
  simp only [Entry.groupPosition,credit f q h now,← (exactLog f q h).1]
  cases w : q.phase <;> simp [stamp,w] at r <;> simp [r]

theorem proceeds :
    q.incomePaidTo now f.yield .sarbashProposal =
      if seen f.events now .refundDebtor then some (.debtor,f.yield)
      else if seen f.events now .payCreditor then some (.creditor,f.yield) else none := by
  have r := visible f q h now .refundDebtor (.inr rfl)
  have p := visible f q h now .payCreditor (.inl rfl)
  cases w : q.phase <;> simp [stamp,w] at r p <;> simp [Entry.incomePaidTo,w,r,p]

variable {P I : Type}
theorem back (s : Sale P I) (within : q.principal ≤ s.priceRubles)
    (deadline : Nat) (pos : 0 < s.priceRubles) (actual : seen f.events now .refundDebtor = true) :
    q.credited now = 0 ∧ q.priceCondition s deadline now = false ∧
    q.priceClaim s within now false =
      some ⟨s.payment.debtor,s.payment.creditor,.perform (SaleAct.pay s.priceRubles)⟩ ∧
    q.priceClaim s within now true = none := by
  obtain ⟨k,m,e⟩ := (visible f q h now _ (.inr rfl)).mp actual
  cases w : q.phase <;> simp [stamp,w] at m
  subst k
  exact refund q s within now deadline _ _ w e pos

end Obligations.Audit.BookDepositCuts
