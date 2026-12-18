import Audit.BookPackageCutsShared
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

local notation "At" => BookPackageCuts.shared part objected intact yes seq law prior

theorem examples105 :
    At false own true 3 2 2 1 1 0 2 1 1 ∧
    At true own true 3 2 2 1 1 1 3 1 1 ∧
    At false own true 3 3 2 2 1 0 2 0 0 ∧
    At false own false 3 2 2 1 0 1 3 0 1 ∧
    ¬ At false own true 3 2 2 3 1 0 2 1 0 ∧
    ¬ At true own false 3 2 2 2 1 0 2 0 0 := by
  simp only [← BookPackageCuts.decision105]
  decide

theorem inverse105 (h : At bad own kept gross senior cap spent n x y z w) :
    (x = 0 ↔ bad = false ∧ 0 < n) ∧ y = x+2 ∧
    (z = 1 ↔ kept = true ∧ senior < gross) ∧
    (w = 1 ↔ spent < cap) ∧ (w = 0 ↔ spent = cap) := by
  rw [← BookPackageCuts.decision105,BookPackageCuts.accept,decide_eq_true_eq] at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true] at h
  split at h <;> split at h <;> simp_all <;> omega

theorem boundary105 (votes : List (StatutoryDebt.Assent Nat Nat)) :
    (BookPackageCuts.accept bad kept gross senior cap spent n x y z w = true ↔
      At bad own kept gross senior cap spent n x y z w) ∧
    (At bad own kept gross senior cap spent n x y z w → (w = 0 ↔ spent = cap)) ∧
    offset false false prior false 3 n = .ok ⟨.belongsToAnother,1,3⟩ ∧
    (cover false true).map DebtAssumption.Cover.status =
      (BookPledged.cover .release true).map DebtAssumption.Cover.status ∧
    (cover true true).map DebtAssumption.Cover.status =
      (BookPledged.own true).map DebtAssumption.Cover.status ∧
    ({estate false false cap spent with assents := votes}).atTime last last =
      .ok ⟨.passed,[⟨7,.estate (some cap)⟩],some start⟩ ∧
    inheritance false false 2 1 = .ok (1,some 1) ∧
    inheritance false false 2 2 = .ok (1,some 0) ∧
    inheritance false false 2 3 = .error .capacity ∧
    flags [102] (some true) = BookPackage.flags ["цена"] (some true) 20 24 ∧
    positions false false false [102] none = .ok (some 1,3,some .originalOnly,1) ∧
    ((packageCase false false false [102] (some true)).assess ⟨50,5⟩ ⟨50,5⟩).map
      ContractTransfer.Decision.status = .error .severabilityEvidence := by
  have a := examples false false
  exact ⟨BookPackageCuts.decision105 ..,fun h => (inverse105 part objected intact yes seq law prior bad own kept gross senior cap spent n x y z w h).2.2.2.2,
    single ..,contrast.2.1,contrast.2.2.2,noVote ..,a.1,a.2.1,a.2.2,comparison.2.2.1,withheld⟩

end Obligations.Audit.BookPackageCuts
