import Audit.BookImputeTiers
namespace Obligations.Audit.BookImpute
open PaymentAllocation Consistency Composition

theorem tied (b r : Amounts) (paid : Nat) :
    execute [[b.first,b.second]] paid = some [[r.first,r.second]] ↔
      Order.proportional.Allows b (min paid b.total) r := by
  rw [run]
  constructor
  · intro h
    have e := conservation _ _ paid h.1
    change r.total = min paid b.total at e
    obtain ⟨le,x,le',_,_⟩ := h.1
    change r.first*b.total = min paid b.total*b.first at x
    rw [← e] at x
    simp only [Amounts.total,Nat.mul_add,Nat.add_mul] at x
    exact ⟨le,le',e,by change r.first*b.second = r.second*b.first; omega⟩
  rintro ⟨a,c,e,t⟩
  change r.first*b.second = r.second*b.first at t
  refine ⟨⟨a,?_,c,?_,trivial⟩,trivial⟩
  · change r.first*b.total = min paid b.total*b.first
    rw [← e]
    simp only [Amounts.total,Nat.mul_add,Nat.add_mul,t]
  change r.second*b.total = min paid b.total*b.second
  rw [← e]
  simp only [Amounts.total,Nat.mul_add,Nat.add_mul,t]

def binary (x y : Nat) (a b : Bool) : Pair :=
  ⟨.absent,.usual,fun s => some (match s with | .first => a | .second => b),some (.dated x y)⟩

def strength (a : Bool) : Security := if a then .securedOtherwise else .unsecured

theorem divergence (x y t : Nat) (a b : Bool) :
    choose (binary x y a b) ≠ .ok ((PairTiming.dated x y).defaultOrder (strength a) (strength b) t) ↔
      (x ≤ t ∧ t < y ∧ a = true ∧ b = false) ∨ (y ≤ t ∧ t < x ∧ b = true ∧ a = false) := by
  cases a <;> cases b <;>
    simp [binary,choose,ordinary,intent,chronological,PairTiming.defaultOrder,strength,dates,
      pure,Except.pure,bind,Except.bind,Id.run]
  all_goals repeat' split
  all_goals first | rfl | omega | simp <;> omega

end Obligations.Audit.BookImpute
