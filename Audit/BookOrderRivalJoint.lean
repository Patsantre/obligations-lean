import Audit.BookOrderRivalReply
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Rival
open ClaimTransfer.Priority
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P)
    (vs : I → Input P) (ids : List I)
variable (gs : I → DealFacts String P) (reviews : I → BookFill.Review P)
  (outs : I → Report P)
local notation "keysAt" => keyOf vs (reference ∘ vs)

set_option maxHeartbeats 1500000

def confirmedReplies (r : Relation) (ok : explains ds keysAt r) :=
  ∀ i, let b := certified (chosen ds keysAt r ok) policy i
    ∀ (xs : Lawsuits String P) (y : (planOf (updated b)).Result),
      Witness (planOf (updated b)).model ((planOf (updated b)).view xs) y →
      reply (updated b) y (titleRoot .risk) = riskAnswer (outs i)

theorem rival105 (h : filed ds policy vs) (cover : ∀ i, i ∈ ids)
    (g : ∀ i, gs i = (ds i).facts) (auth : aligned ds policy) :
    check a.journal rows vs ids gs reviews outs = some true ↔
      Portfolio.faithful ds policy vs ids ∧
      (∀ i, reconciled (source ds policy i) (reviews i) (outs i)) ∧
      ∀ r ok, confirmedReplies ds policy vs outs r ok := by
  rw [checked105 ds policy vs ids gs reviews outs h cover g]
  constructor
  · rintro ⟨joint,hit⟩
    refine ⟨joint,hit,?_⟩
    intro r ok i
    exact risk_reply (certified (chosen ds keysAt r ok) policy i)
      (source ds policy i) (reviews i) (outs i) (auth i) (hit i)
  exact fun h => ⟨h.1,h.2.1⟩
end Rival
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
