import Audit.BookClaimHistoryCalc
namespace Obligations.Audit.BookClaimHistoryCover
open BookClaimSetoff (Timing basisDay)
open BookClaimSetoffCase (data link u balances)
open BookClaimMixedTests (r)
open BookClaimRationalOrder (Trial)
open BookClaimCessionTests (buyer)
open BookOverdue (day)
open BookPointLinks (Receipt)
open BookClaimOpening (Key source)
open AssignedSetoff (Reading)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open BookClaimBook BookClaimHistory
open Discharge
open Subsidiary (Portion)
open BookClaimHistoryRun BookClaimHistoryRows BookClaimHistoryRead BookClaimHistoryPosition
open Delay (Side)
open BookClaimHistoryCalc PortionPartitionConsistency

theorem add (x y : Nat → Nat) (lo n : Nat) :
    unitSum (fun i => x i + y i) lo n = unitSum x lo n + unitSum y lo n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [unitSum,ih]; omega

def window (p : Portion) (z a b : Nat) :=
  p.hi-p.lo-((min p.hi z-p.lo)+(min p.hi b-max p.lo a))

theorem pair (p : Portion) (ordered : p.lo ≤ p.hi) (es : List Event) (z a b : Nat)
    (gap : z ≤ a)
    (mem : ∀ i, (⟨0,0⟩ :: es.reverse.map (·.part) : List Portion).any (·.has i) = true ↔
      i < z ∨ (a ≤ i ∧ i < b)) :
    left p es = window p z a b := by
  let f := fun i => if (⟨0,z⟩ : Portion).has i then 1 else 0
  let g := fun i => if (⟨a,b⟩ : Portion).has i then 1 else 0
  have eq : (fun i => if (⟨0,0⟩ :: es.reverse.map (·.part) : List Portion).any (·.has i)
        then 1 else 0) = fun i => f i + g i := by
    funext i
    simp only [mem]
    simp only [f,g,Portion.has,Bool.and_eq_true,decide_eq_true_eq]
    split <;> split <;> split <;> omega
  unfold left window
  rw [covered_exact,eq,add]
  dsimp only [f,g]
  rw [unitSum_piece,unitSum_piece,Nat.add_sub_of_le ordered]
  simp

variable (k z : Nat)
macro "membershipRows" : tactic => `(tactic|
  (intro i
   simp [ends,entered,second,f,g,a,b,c,event,item,Portion.has]
   all_goals omega))

theorem saleAmount (pos : 0 < k) :
    left ⟨0,100*k⟩ (ends (sale k) (second k)) = 0 ∧
    left ⟨0,100*k⟩ (ends (sale k) [f k]) = 90*k := by
  constructor
  · rw [pair ⟨0,100*k⟩ (Nat.zero_le _) _ 0 0 (100*k) (Nat.zero_le _) (by membershipRows)]
    simp only [window]; omega
  · rw [pair ⟨0,100*k⟩ (Nat.zero_le _) _ 0 0 (10*k) (Nat.zero_le _) (by membershipRows)]
    simp only [window]; omega

theorem original (pos : 0 < k) (le : z ≤ 29*k) (p : Portion) (ord : p.lo ≤ p.hi) :
    left p (ends (base k) (first k z)) = window p z (30*k) (290*k) ∧
    left p (ends (base k) (front k z)) = window p z (30*k) (59*k-z) := by
  simp only [first,front]
  split <;> split <;> constructor <;> apply pair p ord <;> first | omega | membershipRows

end Obligations.Audit.BookClaimHistoryCover
