import Audit.BookPackageCutsFile
namespace Obligations.Audit.BookPackageCuts
open BookPaperCuts BookIncomingCuts
open BookAssetCuts (last)
open BookPriceCuts (debt)
open BookAssentCuts (Item)
open Surety (Moment)
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option quotPrecheck false

open StatutoryDebt
def estate (e p : Bool) (cap spent : Nat) : Case Nat Nat Item :=
  {ref := ⟨101,101,96,1,5,start⟩,debt := carried e p,
   ground := .inheritance (.decided true start) (.decided true start) (.decided true start)
     [⟨7,.decided true last,some cap⟩],
   establishedThrough := last,otherEstatePayments := [⟨96,903,⟨50,4⟩,(7,spent)⟩],
   estateCharge := fun _ => some none}

def inheritance (e p : Bool) (cap spent : Nat) :=
  ((estate e p cap spent).balance last last (fun _ n => n)).map fun b =>
    (b.afterPayments,b.recoverable)

variable (e p : Bool) (cap spent award : Nat)
theorem noVote (votes : List (Assent Nat Nat)) :
    ({estate e p cap spent with assents := votes}).atTime last last =
      .ok ⟨.passed,[⟨7,.estate (some cap)⟩],some start⟩ := by
  rw [Case.ordinaryIgnoresAssents (estate e p cap spent) rfl]
  rfl

theorem examples :
    inheritance e p 2 1 = .ok (debt e p,some (debt e p)) ∧
    inheritance e p 2 2 = .ok (debt e p,some 0) ∧
    inheritance e p 2 3 = .error .capacity := by
  cases e <;> cases p <;> refine ⟨?_,?_,?_⟩ <;> rfl

open BookInheritance (Row History)
def series (e p : Bool) (spent award : Nat) : List Row :=
  [⟨debt e false,0,0,debt e false⟩,⟨debt e p,spent,spent,award⟩]

theorem limit :
    History 7 cap 0 (series e p spent award) ↔
      debt e false ≤ cap ∧ spent ≤ cap ∧ min (debt e p) (cap-spent) = award := by
  rw [← BookInheritance.timeline]
  simp [series,BookInheritance.test,BookInheritance.choose]
  by_cases a : award = debt e p <;> simp [a] <;> omega

end Obligations.Audit.BookPackageCuts
