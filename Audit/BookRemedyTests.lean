import Audit.BookRemedyProbe
namespace Obligations.Audit.BookRemedy
open Penalty

def probe (m n : Model) :=
  let a := (base m).penalty+1
  let b := (base m).damages+1
  result m 0 0 == result n 0 0 && result m a 0 == result n a 0 && result m 0 b == result n 0 b

theorem computed (m n : Model) :
    probe m n = true ↔ ∀ x y, result m x y = result n x y := by
  rw [← exact]
  simp [probe,agrees,and_assoc]

theorem same (p a b : Nat) :
    ∀ x y, result ⟨.exclusive,p,a⟩ x y = result ⟨.choosePenalty,p,b⟩ x y := by
  intros; rfl

theorem two (p a : Nat) (u : a ≤ p) :
    (∀ x y, result ⟨.offset,p,a⟩ x y = result ⟨.exclusive,p,a⟩ x y) ↔ p = 0 := by
  rw [← computed]
  simp [probe,result,base,DamagesRule.remaining,Nat.sub_eq_zero_of_le u]
  omega

theorem difference :
    result ⟨.offset,50,40⟩ 0 0 = result ⟨.exclusive,50,40⟩ 0 0 ∧
    result ⟨.offset,50,40⟩ 0 1 = (49,0) ∧ result ⟨.exclusive,50,40⟩ 0 1 = (50,0) := by
  repeat' first | rfl | apply And.intro

end Obligations.Audit.BookRemedy
