import Audit.BookDischargeTests
namespace Obligations.Audit.BookPromise
open IndependentGuarantee
variable {K P : Type}

/-- Each absent reading refers to the same latent number. -/
abbrev Feed (K : Type) := K → Nat → Option Nat

def fill (r : Feed K) (x : Nat) : Feed K := fun k d => some ((r k d).getD x)

variable (r : Feed K) (d : Nat)

def value (x : Nat) : Quantity K → Nat
  | .fixed n => n
  | .observed k => (r k d).getD x
  | .add a b => value x a + value x b
  | .subtract a b => value x a - value x b
  | .atMost cap a => min cap (value x a)
  | .fromDay start a b => if d < start then value x a else value x b

theorem evaluates (q : Quantity K) (x : Nat) :
    q.eval (fill r x) d = some (value r d x q) := by
  induction q <;> simp_all [Quantity.eval,fill,value] <;> split <;> rfl

def slope : Quantity K → Nat
  | .fixed _ => 0
  | .observed k => if (r k d).isSome then 0 else 1
  | .add a b => slope a + slope b
  | .subtract a b => slope a - slope b
  | .atMost _ _ => 0
  | .fromDay start a b => if d < start then slope a else slope b

def weight : Quantity K → Nat
  | .fixed n => n
  | .observed k => (r k d).getD 0
  | .add a b | .subtract a b => weight a + weight b
  | .atMost cap a => cap + weight a
  | .fromDay start a b => if d < start then weight a else weight b

theorem sub_product (a b x : Nat) : (a-b)*x = a*x - b*x := by
  by_cases e : b ≤ a
  · have eq : a*x = (a-b)*x + b*x := by rw [← Nat.add_mul,Nat.sub_add_cancel e]
    rw [eq,Nat.add_sub_cancel]
  have := Nat.mul_le_mul_right x (Nat.le_of_not_le e)
  rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_le e),Nat.zero_mul]
  omega

theorem error_bound (q : Quantity K) (x : Nat) :
    value r d x q ≤ slope r d q * x + weight r d q ∧
    slope r d q * x ≤ value r d x q + weight r d q := by
  induction q with
  | fixed n => simp [value,slope,weight]
  | observed k => cases h : r k d <;> simp [value,slope,weight,h]
  | add a b ia ib => simp only [value,slope,weight,Nat.add_mul]; omega
  | subtract a b ia ib => simp only [value,slope,weight,sub_product]; omega
  | atMost cap a _ => simp only [value,slope,weight,Nat.zero_mul]; omega
  | fromDay start a b ia ib => by_cases e : d < start <;> simp [value,slope,weight,e,ia,ib]

end Obligations.Audit.BookPromise
