import Audit.BookAssentCutsCompare
namespace Obligations.Audit.BookAssentCuts
open ClaimTransfer BookAssetCuts BookPaperCuts
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (excluded intent : Bool) (qty : Option Nat) (n gap : Nat) (met : Bool)

def common (f : Dossier) :=
  trail f = .ok ([1,1],5,0,finalAdvice,2) ∧ papers f = .ok 1 ∧
    Defences.assess (after f) (ground 3) 5 last = .ok .laterGround

def sale :=
  ∃ f, prepare (termsFor n 10 5) = .ok f ∧ common f ∧
    charge f 10 5 = .ok (45,0) ∧ saleTitle (termsFor n 10 5) = .ok (.passed,4,1) ∧
    ((termsFor n 10 5).review last).map Admission.Review.unpaidAdvance = .ok gap ∧
    ((termsFor n 10 5).review last).map Admission.Review.approvalsAndCovenantsMet = .ok met

def statutory :=
  titleAt (insurance excluded intent qty) = .ok (.passed,4,1) ∧
  (issue excluded intent).application .sellerWarranty [] = .ok .natureOfTransfer ∧
  ∃ f, byLaw excluded intent qty = .ok f ∧ common f ∧ charge f 10 5 = .ok (0,0)

theorem saleCriterion :
    sale n gap met ↔ gap = n - 15 ∧ met = decide (n ≤ 15) := by
  let c := termsFor n 10 5
  have debt : (c.review last).map Admission.Review.unpaidAdvance = .ok (n-15) := by
    dsimp only [c]
    rw [review]
    rfl
  have consent : (c.review last).map Admission.Review.approvalsAndCovenantsMet = .ok (decide (n ≤ 15)) := by
    have h := compliance n 10 5
    by_cases a : n ≤ 15
    · rw [decide_eq_true a]
      exact h.mpr a
    · rw [decide_eq_false a]
      dsimp only [c]
      rw [review]
      simp [Except.map,Admission.Review.approvalsAndCovenantsMet,show 0 < n - (10+5) by omega]
  constructor
  · rintro ⟨_,_,_,_,_,x,y⟩
    exact ⟨Except.ok.inj (x.symm.trans debt),Except.ok.inj (y.symm.trans consent)⟩
  · rintro ⟨rfl,rfl⟩
    have h := build n 10 5
    have result := downstream n 10 5 _ h
    have fee := (cashflow n 10 5).1
    rw [pair,h] at fee
    exact ⟨_,h,⟨result.1,(material n 10 5 _ h).1,result.2⟩,Except.ok.inj fee,passed ..,debt,consent⟩

theorem statutoryCriterion :
    statutory excluded intent qty ↔ qty = some 1 ∧ (excluded = false ∨ intent = true) := by
  rw [← eligible]
  refine ⟨fun h => h.1,fun h => ?_⟩
  have e := (material 60 10 5 assigned rfl).2
  exact ⟨h,(byNature excluded intent).2.2,_,instrument _ _ _ h,
    ⟨commonTrail.2.1,e.1,e.2⟩,(cashflow 60 10 5).2⟩

def shared :=
  BookPaperCuts.shared part objected intact yes seq true 1 1 [original] 1 [2] [3] ∧
  sale n gap met ∧ statutory excluded intent qty

def check :=
  decide (qty = some 1 ∧ (excluded = false ∨ intent = true) ∧ gap = n-15 ∧ met = decide (n ≤ 15))

local notation "At" => BookAssentCuts.shared part objected intact yes seq

theorem decision105 :
    check excluded intent qty n gap met = true ↔ At excluded intent qty n gap met := by
  have h := (BookPaperCuts.examples105 part objected intact yes seq).2.2.2.2.2.1
  rw [shared,and_iff_right h,saleCriterion,statutoryCriterion,check,decide_eq_true_eq]
  simp only [and_assoc]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨c,d,a,b⟩,fun ⟨a,b,c,d⟩ => ⟨c,d,a,b⟩⟩

end Obligations.Audit.BookAssentCuts
