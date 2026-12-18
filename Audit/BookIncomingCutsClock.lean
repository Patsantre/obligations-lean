import Audit.BookIncomingCutsFile
namespace Obligations.Audit.BookIncomingCuts
open DebtAssumption BookPaperCuts BookRiskCuts
open BookAssetCuts (last)
open BookPriceCuts (debt)
open BookAssentCuts (Item)
open Surety (Moment)
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option quotPrecheck false

open BookIncoming (direct advance adjust)
def message : Option Moment := some ⟨50,1⟩
def decisionAt (t : Moment) :=
  ordinaryOutcome .debtors agreement.business (tick 10) t message agreement.notBefore

theorem paired (t : Moment) (ok : last.before t = false) :
    agreement.decide (assent false) t last = .ok (decisionAt t) ∧
    agreement.decide (assent true) t last = .ok (adjust (decisionAt t)) ∧
    (adjust (decisionAt t)).mode = (decisionAt t).mode ∧
    (adjust (decisionAt t)).effective = (decisionAt t).effective ∧
    ((adjust (decisionAt t)) = decisionAt t ↔ (decisionAt t).finding ≠ .noConsent) := by
  have later : ∀ x, message = some x → x.before (tick 10) = false := by
    intro x h
    cases h
    rfl
  have twin := BookIncoming.twin agreement.business agreement.notBefore
    (tick 10) t last (tick 9) message rfl ok later
  exact ⟨Agreement.ordinary_decision agreement _ (tick 10) t last message ok rfl
    (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl later,
    Agreement.advance_decision agreement _ (tick 10) t last message 8 (tick 9) rfl rfl ok rfl
    (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl later,twin.2.2⟩

variable (e p prior : Bool)
def start : Moment := ⟨50,2⟩
def transferred : Decision := ⟨.transferred,.replacement,some (tick 10),some start,false⟩
theorem cuts :
    read (file e p prior) ⟨50,0⟩ = .ok (debt e false,
      if prior then .awaitingNotice else .noConsent,.originalOnly,none) ∧
    read (file e p prior) ⟨50,1⟩ = .ok (debt e false,.notYetEffective,.originalOnly,none) ∧
    read (file e p prior) start = .ok (debt e false,.transferred,.replacement,some start) ∧
    read (file e p prior) last = .ok (debt e p,.transferred,.replacement,some start) := by
  cases e <;> cases p <;> cases prior <;> refine ⟨?_,?_,?_,?_⟩ <;> rfl

theorem witness :
    ∃ s, (file e p prior).atTime last last = .ok (s,transferred) ∧
      s.account.remaining = debt e p := by
  have h : ((file e p prior).atTime last last).map Prod.snd = .ok transferred := by
    cases e <;> cases p <;> cases prior <;> rfl
  have k := (cuts e p prior).2.2.2
  unfold read at k
  cases eq : (file e p prior).atTime last last with
  | error issue => rw [eq] at k; contradiction
  | ok pair =>
    rw [eq] at k h
    cases pair with
    | mk s d =>
      simp [Except.map] at h k
      exact ⟨s,by rw [h],k.1⟩

end Obligations.Audit.BookIncomingCuts
