import Audit.BookCoincideIntegration
import Audit.BookInheritanceRange
namespace Obligations.Audit.BookCoheir
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookApportion BookCoincide
open StatutoryDebt (Holder HeirFact)
open ClaimTransfer.Statutory (Evidence)
open Surety (Moment)


structure Budget where
  creditor : String
  others : List String
  debt : Nat
  value : Amounts
  spent : Amounts

namespace Budget
variable (b : Budget)

def valid :=
  distinct b.others ∧ b.creditor ∉ b.others ∧
  ∀ i ∈ b.creditor :: b.others, b.spent i ≤ b.value i

def room (i : String) := b.value i - b.spent i
def capacity := sum b.room b.others
def residual (z : Nat) := b.debt - z
def ceiling (z : Nat) := min (b.residual z) b.capacity
def individual (z : Nat) (i : String) := min (b.residual z) (b.room i)

def collects (z : Nat) (x : Amounts) :=
  z ≤ b.debt ∧ (∀ i ∈ b.others, x i ≤ b.room i) ∧
  (∀ i, i ∉ b.others → x i = 0) ∧ sum x b.others ≤ b.residual z

def pay (n : Nat) : Amounts := level b.room n b.others
end Budget

variable (b : Budget)

theorem holder (h : b.valid) (z : Nat) (i : String) (m : i ∈ b.others) :
    (Holder.mk i (.estate (some (b.value i)))).amount (b.residual z) (b.spent i) =
      .ok (b.individual z i) := by
  have le := h.2.2 i (.tail _ m)
  simp [Holder.amount,Nat.not_lt.mpr le,Surety.Heir.available,Budget.individual,Budget.room]

theorem outside (c : Amounts) (n : Nat) (is : List String) (i : String) (h : i ∉ is) :
    level c n is i = 0 := by
  induction is generalizing n with
  | nil => rfl
  | cons j js ih =>
    have ne : i ≠ j := fun e => h (List.mem_cons.mpr (.inl e))
    simp [level,ne,ih _ (fun m => h (.tail _ m))]

theorem limits (h : b.valid) (z : Nat) (x : Amounts) (ok : b.collects z x) :
    x b.creditor = 0 ∧ sum x b.others ≤ b.ceiling z ∧
    ∀ i ∈ b.others, x i ≤ b.individual z i := by
  have eq := delta b.others x b.room ok.2.1
  have cap := ok.2.2.2
  refine ⟨ok.2.2.1 _ h.2.1,by unfold Budget.ceiling Budget.capacity; omega,?_⟩
  intro i mem
  have a := BookApportion.part _ x _ mem
  have l := ok.2.1 i mem
  unfold Budget.individual; omega

theorem realizable (h : b.valid) (z n : Nat) (e : z ≤ b.debt) :
    (∃ x, b.collects z x ∧ sum x b.others = n) ↔ n ≤ b.ceiling z := by
  constructor
  · rintro ⟨x,ok,rfl⟩
    exact (limits _ h _ x ok).2.1
  intro cap
  unfold Budget.ceiling Budget.capacity at cap
  have eq : sum (b.pay n) b.others = n := by
    rw [Budget.pay,filled _ _ h.1]
    omega
  exact ⟨b.pay n,⟨e,fun i _ => limited ..,fun i m => outside _ _ _ _ m,
    by rw [eq]; omega⟩,eq⟩

end Obligations.Audit.BookCoheir
