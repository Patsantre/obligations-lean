import Audit.BookRecourseOwn
namespace Obligations.Audit.BookRecourse
open IndependentGuarantee IndependentGuarantee.Cover
variable {K P : Type}

structure Item where
  allowed : Nat
  refunded : Nat
  deriving DecidableEq

def openAmount : List Item → Nat
  | [] => 0
  | a::xs => (a.allowed - a.refunded) + openAmount xs

def surplus : List Item → Nat
  | [] => 0
  | a::xs => (a.refunded - a.allowed) + surplus xs

def sum (read : Item → Nat) : List Item → Nat
  | [] => 0
  | a::xs => read a + sum read xs

theorem conservation (xs : List Item) :
    openAmount xs + sum Item.refunded xs = sum Item.allowed xs + surplus xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [openAmount,sum,surplus]; omega

theorem no_surplus (xs : List Item) :
    surplus xs = 0 ↔ ∀ x ∈ xs, x.refunded ≤ x.allowed := by
  induction xs with
  | nil => simp [surplus]
  | cons x xs ih =>
    simp [surplus,← ih,Nat.add_eq_zero_iff]
    omega

def excess (b : LiabilityBalance) := b.due + b.refunded - b.allowed

theorem excess_iff (xs : List Item) (b : LiabilityBalance)
    (allowed : b.allowed = sum Item.allowed xs)
    (returned : b.refunded = sum Item.refunded xs)
    (due : b.due = openAmount xs) : excess b = surplus xs := by
  rw [excess,due,returned,allowed,conservation]
  omega

def splitBook : Account String String :=
  let a := book 30 40
  {a with settlements := a.settlements ++ [("второй",{payment with receipt := {payment.receipt with atTime := ⟨14,2⟩}})], refunds := [("возврат",⟨"платёж",⟨16,1⟩,60⟩)]}

def splitResult := splitBook.liability instrument "RUB" ⟨17,1⟩

theorem pockets :
    splitResult = .ok ⟨200,70,60,30⟩ ∧ splitResult.map excess = .ok 20 := by
  exact ⟨rfl,rfl⟩

end Obligations.Audit.BookRecourse
