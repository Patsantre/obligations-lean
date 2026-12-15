import Audit.BookCoheirClaims
namespace Obligations.Audit.BookCoheir
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookApportion BookCoincide
open StatutoryDebt (Holder HeirFact)
open ClaimTransfer.Statutory (Evidence)
open Surety (Moment)


structure Window where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

variable (b : Budget)

def unknown : Window := ⟨0,b.debt⟩
def capped : Window := ⟨0,min b.debt (b.room b.creditor)⟩
def fixed (n : Nat) : Window := ⟨n,n⟩

def allowed (w : Window) (z : Nat) := w.lo ≤ z ∧ z ≤ w.hi ∧ z ≤ b.debt

def optimal (w : Window) (z : Nat) (x : Amounts) :=
  allowed b w z ∧ b.collects z x ∧ ∀ y, b.collects z y → sum y b.others ≤ sum x b.others

theorem best (h : b.valid) (w : Window) (z n : Nat) :
    (∃ x, optimal b w z x ∧ sum x b.others = n) ↔ allowed b w z ∧ n = b.ceiling z := by
  constructor
  · rintro ⟨x,⟨e,ok,top⟩,rfl⟩
    obtain ⟨y,m,eq⟩ := (realizable _ h z _ e.2.2).mpr (Nat.le_refl _)
    exact ⟨e,Nat.le_antisymm (limits _ h _ _ ok).2.1 (eq ▸ top y m)⟩
  rintro ⟨e,rfl⟩
  obtain ⟨x,m,eq⟩ := (realizable _ h z _ e.2.2).mpr (Nat.le_refl _)
  exact ⟨x,⟨e,m,fun y ok => by rw [eq]; exact (limits _ h _ _ ok).2.1⟩,eq⟩

def bounds (w : Window) : Option Window :=
  if w.lo ≤ min w.hi b.debt then some ⟨b.ceiling (min w.hi b.debt),b.ceiling w.lo⟩ else none

def feasible (w : Window) (n : Nat) :=
  ∃ z x, optimal b w z x ∧ sum x b.others = n

theorem range_exact (h : b.valid) (w : Window) (n : Nat) :
    feasible b w n ↔ ∃ r, bounds b w = some r ∧ r.lo ≤ n ∧ n ≤ r.hi := by
  simp only [feasible,best _ h,bounds,allowed,Budget.ceiling,Budget.residual]
  split
  · constructor
    · rintro ⟨z,ok,e⟩
      exact ⟨_,rfl,by dsimp only; omega,by dsimp only; omega⟩
    rintro ⟨r,e,l,u⟩
    cases e
    dsimp only at l u
    exact ⟨min w.hi (b.debt - n),by omega,by omega⟩
  · constructor
    · rintro ⟨z,ok,_⟩; omega
    rintro ⟨_,e,_⟩; contradiction

theorem open_range (h : b.valid) (n : Nat) :
    feasible b (unknown b) n ↔ n ≤ min b.debt b.capacity := by
  rw [range_exact _ h]
  simp [bounds,unknown,Budget.ceiling,Budget.residual]

theorem capped_range (h : b.valid) (n : Nat) :
    feasible b (capped b) n ↔ min (b.debt - b.room b.creditor) b.capacity ≤ n ∧
      n ≤ min b.debt b.capacity := by
  rw [range_exact _ h]
  simp [bounds,capped,Budget.ceiling,Budget.residual]
  omega

theorem infer_identity (h : b.valid) (w : Window) (n z : Nat) :
    (∃ x, optimal b w z x ∧ sum x b.others = n) ↔
    allowed b w z ∧ n ≤ b.capacity ∧ n + z ≤ b.debt ∧ (n = b.capacity ∨ n + z = b.debt) := by
  rw [best _ h]
  unfold allowed Budget.ceiling Budget.residual
  omega

end Obligations.Audit.BookCoheir
