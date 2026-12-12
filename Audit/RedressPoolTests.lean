import Audit.RedressPool
import Audit.RedressTests
namespace Obligations.Audit.RedressPoolTests
open IndependentGuarantee Variation GuarantorLiability PacketCoverTests RedressTests RedressPool
def second := {proc with demand := "Б"}
def right (n : Nat) := assess capped second
  ({facts with
    demand := "Б", reservedForOthers := some n,
    losses := facts.losses.map (fun x => ("второй убыток",Prod.snd x))}.withCoverPayments book) rates seen
def left (n : Nat) := evaluate capped {facts with reservedForOthers := some n}
def otherAward (n : Nat) : Award String String :=
  ⟨none,0,0,0,100,n,40,Money.paymentDuty "банк" "покупатель"
    (Transfer.mk (.money "RUB")) (n-40)⟩

theorem overbooked :
    left 0 = .ok (award 75) ∧ right 0 = .ok (otherAward 70) ∧
    ReturnCapacity.sum paid returns = 85 ∧
    85 + net (award 75) + net (otherAward 70) = 145 ∧ 115 < 145 :=
  ⟨rfl,rfl,rfl,rfl,by decide⟩

theorem split :
    left 15 = .ok (award 60) ∧ right 15 = .ok (otherAward 55) ∧
    left 30 = .ok (award 45) ∧ right 0 = .ok (otherAward 70) ∧
    85 + net (award 60) + net (otherAward 55) = 115 ∧
    85 + net (award 45) + net (otherAward 70) = 115 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem allocations (n : Nat) :
    Agreed [false,true] 30 (fun i => if i then 60 else 55)
      (fun i => if i then n else 30-n) ↔ n ≤ 30 := by
  rw [exact_pool]
  constructor
  · intro h
    have e : 30 - n + (n + 0) = 30 := h.2
    omega
  · intro h
    constructor
    · intro i _
      cases i <;> simp <;> omega
    · change 30 - n + (n + 0) = 30
      omega

def check (l r : Nat) : Bool :=
  match left l,right r with
  | .ok a,.ok b => checkReserves [false,true] (fun i => net (if i then b else a))
      (fun i => some (if i then r else l))
  | _,_ => false

theorem checked : check 0 0 = false ∧ check 15 15 = true ∧ check 30 0 = true ∧
    check 30 30 = false ∧ checkReserves [false] (fun _ => 0) (fun _ => none) = false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.RedressPoolTests
