import Audit.BookSuretyCutsAmount
namespace Obligations.Audit.BookSuretyCuts
open Surety BookGuarantor
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {K P : Type} [DecidableEq K] [DecidableEq P]

def close (x y : Nat) := x ≤ y+1 ∧ y ≤ x+1

theorem cross (f : Nat → Nat) (step : ∀ n, close (f n) (f (n+1)))
    (a b y : Nat) (ab : a ≤ b)
    (edge : (f a ≤ y ∧ y ≤ f b) ∨ (f b ≤ y ∧ y ≤ f a)) :
    ∃ n, a ≤ n ∧ n ≤ b ∧ f n = y := by
  induction b with
  | zero =>
    have h : a = 0 := by omega
    subst a
    exact ⟨0,by omega,by omega,by omega⟩
  | succ b ih =>
    by_cases eq : f (b+1) = y
    · exact ⟨_,ab,Nat.le_refl _,eq⟩
    have l : a ≤ b := by
      by_cases e : a = b+1
      · rw [e] at edge
        omega
      omega
    obtain ⟨p,q⟩ := step b
    obtain ⟨n,r,s,t⟩ := ih l (by omega)
    exact ⟨n,r,by omega,t⟩

def target (b : Bond K P) (day n : Nat) :=
  netDebt b.loss b.terms.citizen (cap (b.terms.remainingLimit day b.ledger) n)

variable (b : Bond K P) (key : K) (debtor creditor : P) (day price loss : Nat)

theorem ordered (x y : Nat) (h : x ≤ y) :
    target b day x ≤ target b day y ∧ target b day y ≤ target b day x + (y-x) := by
  let l := b.terms.remainingLimit day b.ledger
  have a : cap l x ≤ cap l y ∧ cap l y ≤ cap l x + (y-x) := by
    cases l <;> simp [cap,Option.elim] <;> omega
  obtain ⟨u,v⟩ := residual_mono b.loss b.terms.citizen _ _ a.1
  change netDebt _ _ (cap l x) ≤ netDebt _ _ (cap l y) ∧
    netDebt _ _ (cap l y) ≤ netDebt _ _ (cap l x) + (y-x)
  unfold netDebt
  omega

local notation "F" => due b key debtor creditor day price loss
local notation "A" => available b key debtor creditor day price loss

theorem step (n : Nat) : close (F n) (F (n+1)) := by
  have c : close (A n) (A (n+1)) := by
    unfold close available subtotal
    split
    · cases b.terms.covers .penalty <;> cases b.terms.covers .damages <;>
        simp only [if_true,Bool.false_eq_true,if_false] <;> omega
    omega
  unfold close at c
  change close (target b day (A n)) (target b day (A (n+1)))
  unfold close
  rcases Nat.le_total (A n) (A (n+1)) with h|h <;>
    have := ordered b day _ _ h <;> omega

def pivot (lo hi : Nat) :=
  if b.terms.covers .penalty then max lo (min hi (posted b key day .penalty)) else hi

variable (lo hi : Nat)
local notation "M" => pivot b key day lo hi

theorem inside (h : lo ≤ hi) : lo ≤ M ∧ M ≤ hi := by unfold pivot; split <;> omega

theorem shape (n : Nat) (l : lo ≤ n) (u : n ≤ hi) :
    F M ≤ F n ∧ F n ≤ max (F lo) (F hi) := by
  have e : A M ≤ A n ∧ A n ≤ max (A lo) (A hi) := by
    unfold available subtotal pivot
    split
    · cases b.terms.covers .penalty <;> cases b.terms.covers .damages <;>
        simp only [if_true,Bool.false_eq_true,if_false] <;> omega
    omega
  refine ⟨(ordered b day _ _ e.1).1,?_⟩
  rcases Nat.le_total (A lo) (A hi) with h|h
  · exact Nat.le_trans (ordered b day (A n) (A hi) (by omega)).1 (Nat.le_max_right ..)
  · exact Nat.le_trans (ordered b day (A n) (A lo) (by omega)).1 (Nat.le_max_left ..)

theorem image (h : lo ≤ hi) (y : Nat) :
    (∃ k, lo ≤ k ∧ k ≤ hi ∧ F k = y) ↔ F M ≤ y ∧ y ≤ max (F lo) (F hi) := by
  constructor
  · rintro ⟨k,l,u,rfl⟩
    exact shape b key debtor creditor day price loss lo hi k l u
  intro e
  obtain ⟨l,u⟩ := inside b key day lo hi h
  have s := step b key debtor creditor day price loss
  by_cases p : y ≤ F lo
  · obtain ⟨k,a,d,r⟩ := cross F s lo M y l (.inr ⟨e.1,p⟩)
    exact ⟨k,a,Nat.le_trans d u,r⟩
  obtain ⟨k,a,d,r⟩ := cross F s M hi y u (.inl ⟨e.1,by omega⟩)
  exact ⟨k,Nat.le_trans l a,d,r⟩

end Obligations.Audit.BookSuretyCuts
