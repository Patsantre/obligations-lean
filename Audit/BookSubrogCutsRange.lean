import Audit.BookSuretyCutsComplete
import Audit.BookSubrogationTests
import Audit.BookSecurityGapsCore
namespace Obligations.Audit.BookSubrogCuts
open Surety BookSubrogation
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {K P : Type} [DecidableEq K] [DecidableEq P]

structure Report (P : Type) where
  other : Nat
  budget : Nat
  soldFor : Nat
  offeredCash : Nat
  toSurety : Nat
  heir : Heir P
  inherited : Nat

variable (r : Report P) (gross prior y p : Nat)

def balances : Balances := ⟨gross-p,prior+p⟩

def retained := min y (y+r.other-r.budget)

def defence :=
  ∃ x z, BookSubrogation.shared y r.other r.budget x z ∧ p ≤ x

theorem defenceExact : defence r y p ↔ p ≤ retained r y := by
  unfold defence retained
  constructor
  · rintro ⟨x,z,h,u⟩
    exact Nat.le_trans u ((can_refuse ..).mp ⟨z,h⟩).2
  intro h
  obtain ⟨z,e⟩ := (can_refuse y r.other r.budget (min y (y+r.other-r.budget))).mpr (by omega)
  exact ⟨_,z,e,h⟩

local notation "B" => balances gross prior p
local notation "S" => r.soldFor
local notation "C" => r.offeredCash
local notation "N" => r.toSurety
local notation "A" => r.inherited

def proceeds :=
  ∃ es, offered es = C ∧ sold es = S ∧ (B).surety - (run B es).surety = N

def first := if N = 0 then 0 else gross + N - (S+C)
def last := max (N-prior) (gross+N-S)
abbrev feasible := N ≤ S ∧ (prior ≤ N ∨ S ≤ gross+N)

theorem proceedsExact (h : p ≤ gross) :
    proceeds r gross prior p ↔ feasible r gross prior ∧ N ≤ prior+p ∧
      first r gross ≤ p ∧ p ≤ last r gross prior := by
  rw [proceeds,all_orders,payout,payout]
  simp only [balances,feasible,first,last]
  split <;> omega

def capacity := r.heir.inheritedValue - r.heir.usedForEstateDebts

def estate := r.heir.available (prior+p-N) = A

def heirFloor := N+A-prior
def heirCeiling := if A < capacity r then N+A-prior else gross

theorem estateExact (h : p ≤ gross) :
    N ≤ prior+p ∧ estate r prior p ↔
    A ≤ capacity r ∧ (A = capacity r ∨ prior ≤ N+A) ∧
    heirFloor r prior ≤ p ∧ p ≤ heirCeiling r gross prior := by
  unfold estate Heir.available heirFloor heirCeiling capacity
  split <;> omega

def explains := p ≤ gross ∧ defence r y p ∧ proceeds r gross prior p ∧ estate r prior p

def admissible := decide (feasible r gross prior ∧ A ≤ capacity r ∧
  (A = capacity r ∨ prior ≤ N+A))

def low := max (first r gross) (heirFloor r prior)
def high := min (min gross (retained r y)) (min (last r gross prior) (heirCeiling r gross prior))

theorem exactPayment :
    explains r gross prior y p ↔ admissible r gross prior = true ∧
    low r gross prior ≤ p ∧ p ≤ high r gross prior y := by
  simp only [explains,defenceExact,admissible,decide_eq_true_eq,low,high,
    Nat.max_le,Nat.le_min]
  constructor
  · rintro ⟨g,d,s,e⟩
    obtain ⟨v,l,a,b⟩ := (proceedsExact _ _ _ _ g).mp s
    obtain ⟨c,k,f,t⟩ := (estateExact _ _ _ _ g).mp ⟨l,e⟩
    exact ⟨⟨v,c,k⟩,⟨a,f⟩,⟨g,d⟩,b,t⟩
  rintro ⟨⟨v,c,k⟩,⟨a,f⟩,⟨g,d⟩,b,t⟩
  obtain ⟨l,e⟩ := (estateExact _ _ _ _ g).mpr ⟨c,k,f,t⟩
  exact ⟨g,d,(proceedsExact _ _ _ _ g).mpr ⟨v,l,a,b⟩,e⟩

end Obligations.Audit.BookSubrogCuts
