import Audit.BookPackageCutsHeir
import Audit.BookPackageCutsOffset
import Audit.BookPackageCutsPledge
namespace Obligations.Audit.BookPackageCuts
open BookPaperCuts BookIncomingCuts
open BookAssetCuts (last)
open BookPriceCuts (debt)
open BookAssentCuts (Item)
open Surety (Moment)
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option quotPrecheck false
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (law prior bad own kept : Bool) (gross senior cap spent n x y z w : Nat)

theorem previous :
    BookIncomingCuts.shared part objected intact yes seq law false false prior false 3 n 1 3 := by
  rw [← BookIncomingCuts.decision105]
  rfl

def shared (i j k h : Bool) (s : Sequence) (l a b o keep : Bool)
    (v rank ceiling taken amount left rest sale heir : Nat) :=
  BookIncomingCuts.shared i j k h s l false false a false 3 amount 1 3 ∧
  (file false false a).incomingAct {ref} side last last = .ok (some ⟨7,5,.perform 8⟩) ∧
  (file false false false).pledgeProceeds (collateral o keep) 11 ⟨v,rank⟩ last last = .ok sale ∧
  BookInheritance.History (7 : Nat) ceiling 0 (series false false taken heir) ∧
  applyOffset a b amount = some ⟨if b then .belongsToAnother else .ownClaim,left,rest⟩

def accept (b keep : Bool) (v rank ceiling taken amount left rest sale heir : Nat) :=
  decide (sale = (if keep && rank < v then 1 else 0) ∧
    (1 ≤ ceiling ∧ taken ≤ ceiling ∧ min 1 (ceiling-taken) = heir) ∧
    left = (if !b && amount > 0 then 0 else 1) ∧ rest = left+2)

theorem decision105 :
    BookPackageCuts.accept bad kept gross senior cap spent n x y z w = true ↔
      BookPackageCuts.shared part objected intact yes seq law prior bad own kept gross senior cap spent n x y z w := by
  rw [BookPackageCuts.shared,and_iff_right (BookPackageCuts.previous part objected intact yes seq law prior n),
    and_iff_right (additional prior),priority,Except.ok.injEq,limit,cash,BookPackageCuts.accept,
    decide_eq_true_eq]
  rw [eq_comm (a := z)]
  rfl

end Obligations.Audit.BookPackageCuts
