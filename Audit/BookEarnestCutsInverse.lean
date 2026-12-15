import Audit.BookEarnestCutsEvidence
import Audit.BookEarnestCutsFund
namespace Obligations.Audit.BookEarnestCuts
open EarnestMoney EarnestMoney.Settlement SecurityPayment
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

def damage (original : Bool) := if original then 30 else 55

def predicted (original first : Bool) (r : Nat) :=
  leftOver (40-r) 17 (damage original) first

def possible (original first : Bool) (x y : Nat) :=
  ∃ r, r ≤ 40 ∧ predicted original first r = (x,y)

def fits (original first : Bool) (x y : Nat) :=
  let d := damage original
  let r := x+y+40-(17+d)
  decide (17+d ≤ x+y+40 ∧ r ≤ 40 ∧ predicted original first r = (x,y))

theorem inversion (original first : Bool) (r x y : Nat) (bound : r ≤ 40)
    (eq : predicted original first r = (x,y)) :
    x+y+40 = 17+damage original+r := by
  have h := exactTotal (40-r) 17 (damage original) first
  unfold predicted at eq
  rw [eq] at h
  simp only at h
  cases original <;> simp [damage] at * <;> omega

theorem recognize (original first : Bool) (x y : Nat) :
    fits original first x y = true ↔ possible original first x y := by
  simp only [fits,decide_eq_true_eq]
  constructor
  · exact fun h => ⟨_,h.2⟩
  · rintro ⟨r,h,e⟩
    have a := inversion original first r x y h e
    have b : x+y+40-(17+damage original) = r := by omega
    rw [b]
    exact ⟨by omega,h,e⟩

theorem ambiguous (x y : Nat) :
    ((∃ first, possible true first x y) ∧ (∃ first, possible false first x y)) ↔
      (x = 17 ∧ 15 ≤ y ∧ y ≤ 30) := by
  have both (p : Bool → Prop) : (∃ b, p b) ↔ p false ∨ p true := by
    constructor
    · rintro ⟨b,h⟩
      cases b
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h|h)
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
  simp only [both,← recognize, fits,decide_eq_true_eq,predicted,damage,
    leftOver,Prod.mk.injEq]
  simp
  omega

theorem totalsOnly (original : Bool) (z : Nat) :
    (∃ first r, r ≤ 40 ∧ (predicted original first r).1 + (predicted original first r).2 = z) ↔
      17 + damage original ≤ z + 40 ∧ z ≤ 17 + damage original := by
  simp only [predicted,exactTotal]
  constructor
  · rintro ⟨_,r,h,e⟩
    omega
  · intro h
    refine ⟨true,z+40-(17+damage original),by omega,?_⟩
    cases original <;> simp [damage] at * <;> omega

end Obligations.Audit.BookEarnestCuts
