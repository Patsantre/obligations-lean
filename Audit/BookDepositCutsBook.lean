import Audit.BookDepositCutsCut
namespace Obligations.Audit.BookDepositCuts
open Deposit BookLodging BookLodgeTrace SubstitutePerformance
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {v : Venue} {day n face : Nat}

variable (f : File) (q : Cash f.venue f.lodged)

def timeline :=
  q.principal = f.principal ∧ (q.notified = true ↔ notified f.events) ∧
  q.edition = .book2016 ∧
  (∀ now, q.credited now = amount f now ∧
    q.incomePaidTo now f.yield .sarbashProposal =
      if seen f.events now .refundDebtor then some (.debtor,f.yield)
      else if seen f.events now .payCreditor then some (.creditor,f.yield) else none) ∧
  (∀ (s : Sale Nat Unit) (w : q.principal ≤ s.priceRubles) now deadline,
    0 < s.priceRubles → seen f.events now .refundDebtor = true →
      q.credited now = 0 ∧ q.priceCondition s deadline now = false ∧
      q.priceClaim s w now false =
        some ⟨s.payment.debtor,s.payment.creditor,.perform (SaleAct.pay s.priceRubles)⟩ ∧
      q.priceClaim s w now true = none) ∧
  (∀ (m size : Nat) (opening : SolidaryCreditors.External m size)
     (within : q.principal ≤ opening.remaining) (i : Fin m) now,
    q.groupPosition opening within now i =
      (opening.remaining - amount f now,
        if seen f.events now .payCreditor then some ⟨i,f.principal⟩ else none))

def sound :=
  ∃ d, calculate f = some d ∧ d.lastDay ≤ f.asOf ∧ timeline f d

def admitted :=
  decide (route .book2016 .money f.venue f.basis = .ordinaryDeposit) &&
    (trace f.lodged .held f.events).isSome &&
    decide (finishDay f.lodged f.events ≤ f.asOf)

theorem soundExact : admitted f = true ↔ sound f := by
  have eq : admitted f = true ↔ ∃ s, good f s := by
    have r := route_iff .money f.venue f.basis
    simp only [true_or,true_and] at r
    simp only [admitted,Bool.and_eq_true,decide_eq_true_eq,r,good]
    cases trace f.lodged .held f.events <;> simp
  simp only [eq,← valid_iff]
  constructor
  · rintro ⟨_,d,h,_,e⟩
    have u := effects f d h e
    exact ⟨d,h,e,(exactLog f d h).1,u.2.2.1,u.2.2.2,
      fun now => ⟨credit f d h now,proceeds f d h now⟩,
      fun s w now deadline => back f d h now s w deadline,
      fun _ _ a w i now => receipt f d h now a w i⟩
  rintro ⟨d,h,e,_⟩
  exact ⟨_,d,h,rfl,e⟩

theorem noGround (o : Obstacles) (b : f.basis = .legal o)
    (no : o.cannotPerformBecauseOfFactsBelow = false) : ¬ sound f := by
  rw [← soundExact,admitted,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    route_iff,b]
  simp [basisOK,obstacle,no]

theorem uniqueDay (h : calculate f = some q) (k : Nat) (e : Event) (m : movement e)
    (atK : (k,e) ∈ f.events) (now : Nat) :
    seen f.events now e = true ↔ k ≤ now := by
  have z := ((exactLog f q h).2 k e m).mpr atK
  rw [visible f q h now e m,z]
  simp

theorem restored (h : calculate f = some q) (k : Nat)
    (atK : (k,Event.refundDebtor) ∈ f.events) (now : Nat) :
    q.credited now = if f.lodged ≤ now ∧ now < k then f.principal else 0 := by
  have eq := uniqueDay f q h k _ (.inr rfl) atK now
  rw [credit f q h now,amount]
  simp only [Ne,eq,Nat.not_le]

end Obligations.Audit.BookDepositCuts
