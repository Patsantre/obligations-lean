import Audit.BookAssentCutsShared
namespace Obligations.Audit.BookAssentCuts
open ClaimTransfer BookAssetCuts BookPaperCuts
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (excluded intent : Bool) (qty : Option Nat) (n gap : Nat) (met : Bool)

local notation "At" => BookAssentCuts.shared part objected intact yes seq

theorem examples105 :
    At true true (some 1) 60 45 false ∧ At false false (some 1) 15 0 true ∧
    At false true (some 1) 0 0 true ∧ ¬ At true false (some 1) 60 45 false ∧
    ¬ At true true (some 1) 60 45 true ∧ ¬ At true true (some 2) 15 0 true ∧
    ¬ At false true none 15 0 true := by
  simp only [← decision105]
  decide

theorem inverse105 :
    At excluded intent qty n gap met ↔
      qty = some 1 ∧ (excluded = true → intent = true) ∧
      ((met = true ∧ gap = 0 ∧ n ≤ 15) ∨ (met = false ∧ 0 < gap ∧ n = gap+15)) := by
  rw [← decision105,check,decide_eq_true_eq]
  cases excluded <;> cases intent <;> cases met <;> simp <;> omega

theorem unique105 (h : At excluded intent qty n gap met) (pos : 0 < gap)
    (m : Nat) (alt : At excluded intent qty m gap met) : n = m := by
  have a := ((inverse105 ..).mp h).2.2
  have b := ((inverse105 ..).mp alt).2.2
  omega

theorem boundary105 (old new : Nat) :
    (check excluded intent qty n gap met = true ↔ At excluded intent qty n gap met) ∧
    (At excluded intent qty n gap met → 0 < gap →
      ∀ m, At excluded intent qty m gap met → n = m) ∧
    (pair n old new = .ok (charge subrogated old new) ↔ old+new = 60) ∧
    (project (termsFor n old new)).map (fun p => (p.1,p.2.1,p.2.2.1)) =
      (BookAssent.read (BookAssent.exampleCase true false .book2016 n old new)).map
        (fun p => (p.1,p.2.1,p.2.2.1)) ∧
    approval .unresolved = .error .identityEvidence ∧
    vote false last = .ok ([7,8],[8],.challengeable) ∧
    status (voters true) = .ok (0,false,false) ∧
    next (verdict false 8) = .error (.core .notSuccessive) ∧
    next (voters false) = .ok ([1,1],5,0,finalAdvice,2) ∧
    ((duplicated false).atTime last).map (·.account.remaining) = .error .conflict ∧
    ((duplicated true).atTime last).map (·.account.remaining) = .error .notSuccessive ∧
    titleAt (insurance true true none) = .error .allocation := by
  exact ⟨decision105 ..,unique105 part objected intact yes seq excluded intent qty n gap met,
    sameReport ..,BookAssentCuts.compare ..,identities.2.2.1,approvals.2.1,
    approvals.2.2.2.2.1,adverse.2.2.1,adverse.2.2.2,duplicate.1,duplicate.2,branches.2.2.2.1⟩

end Obligations.Audit.BookAssentCuts
