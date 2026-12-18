import Audit.BookLossCutsFile
namespace Obligations.Audit.BookLossCuts
open Damages Damages.Cover
open CoverDamageExamples (endWork)
open Surety (Moment)
open Penalty (DamagesRule)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option quotPrecheck false

theorem noFailure (rule : DamagesRule) :
    (ledger rule).award none (day 20) (day 30) Prod.mk = .ok {} :=
  noBreachNoSecondaryDuty _ _ _ _ rfl rfl

theorem pricing (d : Nat) :
    market.basis (day d) = .ok ("Тула",24) ↔ 24 ≤ d :=
  BookPointLoss.price market "Тула" 24 .agreement (day d) rfl

theorem saved (a b : Nat) :
    (Head.mk "доход" (day 22) (proved 23) (.profit (proved 23) ⟨a,b,0,0⟩)).value
      market (day 26) (day 30) = .ok ⟨0,a-b⟩ := by
  rw [← costsSavedReduceLoss]
  rfl

theorem missing :
    (Head.mk actual.id (day 22) (proved 23) (.actual (.judicial none))).value market (day 22) (day 23)
      = .error (.estimateRequired actual.id) := by
  exact provedLossNeedsValuation ..

def cease : Restraint Nat Nat Nat :=
  {contract := 101,id := 104,duty := ⟨7,5,.refrain 9⟩,start := ⟨21,1⟩,completeThrough := ⟨32,1⟩,
   canEnjoin := BookPointLoss.yes,
   threats := [⟨101,7,9,⟨23,1⟩,some ⟨26,1⟩,BookPointLoss.yes⟩]}

def live (d : Nat) := (cease.injunction ⟨d,1⟩ ⟨32,1⟩).map Option.isSome

theorem threatWindow :
    live 22 = .ok false ∧ live 23 = .ok true ∧ live 26 = .ok false ∧
    live 23 = (BookPointLoss.stop.injunction (BookPointLoss.date 3) (BookPointLoss.date 12)).map Option.isSome := by
  rw [BookPointLoss.threat.2.1]
  refine ⟨?_,?_,?_,?_⟩ <;> rfl

end Obligations.Audit.BookLossCuts
