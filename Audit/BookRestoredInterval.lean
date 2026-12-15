import Audit.BookRestoredLoss
namespace Obligations.Audit.BookRestored
open Damages
open Surety (Moment)

def possible (a b p t n : Nat) :=
  ∃ x y, x+y = t ∧ net a b p x y = .ok n

theorem interval (a b p t n : Nat) :
    possible a b p t n ↔ a+b-t+p ≤ n ∧ n ≤ a+b-min t (min a b)+p := by
  simp only [possible,formula,Except.ok.injEq]
  constructor
  · rintro ⟨x,y,h,e⟩
    omega
  intro h
  by_cases z : n = a+b-t+p
  · exact ⟨min a t,t-min a t,by omega,by omega⟩
  by_cases le : a ≤ b
  · exact ⟨t-(b+p-n),b+p-n,by omega,by omega⟩
  exact ⟨a+p-n,t-(a+p-n),by omega,by omega⟩

theorem insensitive (a b p t : Nat) :
    (∀ m n, possible a b p t m → possible a b p t n → m = n) ↔
      t ≤ min a b ∨ a+b = 0 := by
  simp only [interval]
  constructor
  · intro h
    have := h (a+b-t+p) (a+b-min t (min a b)+p) (by omega) (by omega)
    omega
  intros; omega

theorem disputed : possible 100 50 20 80 90 ∧ possible 100 50 20 80 120 ∧
    ¬possible 100 50 20 80 121 := by
  simp only [interval]; decide

end Obligations.Audit.BookRestored
