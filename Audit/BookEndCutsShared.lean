import Audit.BookEndCutsFile
namespace Obligations.Audit.BookEndCuts
open Discharge BookPaper
open PersonalLiquidationConsistency (Sequence)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable (part objected intact yes : Bool) (seq : Sequence)
variable (left paid x y cut : Nat) (reg divisible : Bool)

def previous (p o i h : Bool) (s : Sequence) (n : Nat) :=
  BookFaultCuts.shared p o i h s (some true) (some true) (some true) (some false) (2100+n) n

theorem previousRange :
    previous part objected intact yes seq left ↔ 200 ≤ left ∧ left ≤ 350 := by
  rw [previous,← BookFaultCuts.decision105,BookFaultCuts.accept,decide_eq_true_eq]
  simp only [and_self, true_and]
  omega

def shared (p o i h : Bool) (s : Sequence) (n m t u v : Nat) (r d : Bool) :=
  previous p o i h s n ∧ possible n ∧ applied n m t u v r d

def accept (n m t u v : Nat) (r d : Bool) :=
  decide (225 ≤ n ∧ n ≤ 325 ∧ m ≤ n ∧ (d = false → m = n) ∧ t ≤ v ∧ (r = true → u ≤ v))

theorem decision105 :
    accept left paid x y cut reg divisible = true ↔
    shared part objected intact yes seq left paid x y cut reg divisible := by
  rw [accept,decide_eq_true_eq,shared,previousRange,interval,timing]
  exact ⟨fun h => ⟨by omega,⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.2.1.1,h.2.1.2,h.2.2⟩⟩

end Obligations.Audit.BookEndCuts
