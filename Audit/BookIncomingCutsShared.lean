import Audit.BookIncomingCutsForm
import Audit.BookIncomingCutsOffset
namespace Obligations.Audit.BookIncomingCuts
open DebtAssumption BookPaperCuts BookRiskCuts
open BookAssetCuts (last)
open BookPriceCuts (debt)
open BookAssentCuts (Item)
open Surety (Moment)
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option quotPrecheck false
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (law e p prior mine : Bool) (q n remaining unused : Nat)

theorem previous :
    BookRiskCuts.shared part objected intact yes seq law e p false (debt e p) (low e p) 0 0 := by
  rw [← BookRiskCuts.decision105]
  cases e <;> cases p <;> decide

def shared (i j k h : Bool) (s : Sequence) (l a b c own : Bool) (amount declared left rest : Nat) :=
  BookRiskCuts.shared i j k h s l a b false (debt a b) (low a b) 0 0 ∧
  bring l a b = .ok (carried a b) ∧
  (BookIncoming.adjust (decisionAt last)).effective = (decisionAt last).effective ∧
  read (documented a b c (.paper true)) last =
    .ok (debt a b,.transferred,.replacement,some start) ∧
  argue a b c (.individual 1) start = .ok false ∧
  offset a b c own amount declared =
    .ok ⟨if own then .ownClaim else .belongsToAnother,left,rest⟩

def accept (a b own : Bool) (amount declared left rest : Nat) :=
  let take := if !a && !b && own && amount > 0 && declared > 0 then 1 else 0
  decide (left + take = debt a b ∧ rest + take = amount)

theorem decision105 :
    BookIncomingCuts.accept e p mine q n remaining unused = true ↔
      BookIncomingCuts.shared part objected intact yes seq law e p prior mine q n remaining unused := by
  have h := (forms e p prior).1.trans (cuts e p prior).2.2.2
  have b := (defence e p prior).2.2.1.trans BookInvoke.distinction.2.1
  rw [BookIncomingCuts.shared,and_iff_right (previous part objected intact yes seq law e p),
    and_iff_right (handoff law e p),and_iff_right (paired last rfl).2.2.2.1,
    and_iff_right h,and_iff_right b,payments]
  simp only [BookIncomingCuts.accept,decide_eq_true_eq,Except.ok.injEq,SetoffReview.mk.injEq,true_and]
  exact (recovered e p mine q n remaining unused).symm

end Obligations.Audit.BookIncomingCuts
