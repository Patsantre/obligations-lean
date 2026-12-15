import Audit.BookActRegisterDecision
namespace Obligations.Audit.BookActRegister
open BookNamedBond (Scenario consistent)
open BookPrioritySheet BookChoiceGroups BookRemedies BookFill
open PersonalLiquidationConsistency (Sequence)
open PartialPerformanceConsistency
open BookFill.ChargeTests BookSuretyPayment ParagraphSources Paragraphs
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable (part objected intact yes : Bool) (seq : Sequence) (delta : Int)
variable (f : File) (g : Option Pick) (a : Account) (m : Menu)
variable (mail : BookChoiceGroups.Mail) (gs : Grants)
variable (x : Case) (xs : List Case) (detail : Bool) (prices : BookCostRegister.Prices) (limit : Horizon)

local notation "Ledger" => shared part objected intact yes seq delta f g a m mail gs
variable (y : Case)
theorem distinguish105
    (before : Ledger x [y] detail prices limit) :
    (¬ Ledger x [y] detail prices none) ↔ plan x.2 ≠ plan y.2 := by
  apply not_congr
  have k := (together105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp before
  rw [together105]
  constructor
  · exact fun h => (h.2 y (by simp)).2
  intro eq
  refine ⟨k.1,?_⟩
  intro w mem
  refine ⟨(k.2 w mem).1,?_⟩
  simp at mem
  rcases mem with rfl|rfl
  · rfl
  exact eq

open UnilateralConsistency UnilateralExercise
variable (u v : BookCostRegister.Case)

theorem readings105 (h : FileAct)
    (before : Ledger (u,.ordinary h .sarbash) [(v,.ordinary h .plenum54)] detail prices limit) :
    (¬ Ledger (u,.ordinary h .sarbash) [(v,.ordinary h .plenum54)] detail prices none) ↔
      (∃ d, h.agreement.inEffect h.notice d = true) ∧ h.agreement.business = .both ∧
      (h.agreement.grant h.notice.act).agreedFee ≠ 0 ∧ exceptionApplies h = true :=
  (distinguish105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ before).trans (readingsExact h)

theorem private105 (grant : Grant) (delivery : Delivery) (ok : Bool)
    (before : Ledger (u,.personal grant delivery ok true)
      [(v,.personal grant delivery ok false)] detail prices limit) :
    (¬ Ledger (u,.personal grant delivery ok true)
      [(v,.personal grant delivery ok false)] detail prices none) ↔
      ok = true ∧ delivery.day ≠ none ∧ grant.direct = .none ∧ grant.clause = true ∧
      grant.clauseOtherwiseValid = true ∧ grant.speciallyPermittedClause = false :=
  (distinguish105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ before).trans (privateExact grant delivery ok)

end Obligations.Audit.BookActRegister
