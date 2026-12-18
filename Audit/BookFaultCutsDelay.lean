import Audit.BookFaultCutsFile
namespace Obligations.Audit.BookFaultCuts
open Damages BookMixedRisk
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option quotPrecheck false

open BookOverdue (history day)
def blocked := history 8 10
def actor : Responsibility.Case Nat Nat :=
  {ref := BookStaff.claim,closed := some (day 20),factsAt := fun _ =>
    {wrongful := yes,inBusiness := yes}}
def demand : PerformanceAfterLiability.Refusal Nat Nat :=
  ⟨⟨0,1⟩,20,10,day 6,yes,yes⟩
def scope : Subsidiary.Portion := ⟨0,1⟩
def mistaken : File Nat Nat :=
  {ref := BookStaff.claim,market := {place := 8,currency := 7},completeThrough := day 20,heads := []}
def excuse : Delay.Excuse Nat := ⟨no,fun _ => no,none⟩

theorem barrier (d : Nat) :
    BookBarrier.active 8 10 d = some true ↔ 8 ≤ d ∧ d < 10 := by
  rw [BookBarrier.exactInterval,Option.some.injEq,decide_eq_true_eq]

theorem without :
    blocked.covers actor scope (.delay (day 9)) (day 20) = .ok (some false) ∧
    blocked.refusal scope (day 7) demand (day 12) (day 20) = .ok false ∧
    blocked.creditorAward 2 [6] scope (day 8) (day 12) (day 20) excuse mistaken Prod.mk =
      .error .scope := by
  have h : blocked.position scope (day 9) (day 20) =
      .ok ⟨1,1,⟨1,1⟩,⟨1,1⟩,⟨0,0⟩⟩ := by rfl
  exact ⟨Delay.no_delay_ground _ _ _ _ _ _ rfl h (by decide),
    BookPointLoss.premature _ _ _ _ _ _ rfl rfl,
    BookPointLoss.wrongSide _ _ _ _ _ _ _ _ _ _ (by decide)⟩

theorem resumption :
    blocked.covers actor scope (.delay (day 10)) (day 20) = .ok (some true) := by rfl

end Obligations.Audit.BookFaultCuts
