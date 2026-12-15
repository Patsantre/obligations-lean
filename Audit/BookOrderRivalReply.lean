import Audit.BookOrderRivalRead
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

open ParagraphSources
set_option maxHeartbeats 2000000

def riskArgs (P : Type) [DecidableEq P] :
    (Paragraphs.entry (titleRoot .risk)).schema.Parameters :=
  ⟨String,P,inferInstance,inferInstance,Unit,PUnit.unit⟩

def riskQuestion (c : Case P) : Question :=
  ⟨titleRoot .risk,riskArgs P,riskAt c.payment c.split c.deal c.cut c.facts⟩

def riskAnswer (out : Report P) : Identity.Reply :=
  ⟨titleRoot .risk,riskArgs P,some out.risk⟩

def aligned := ∀ i, query (applyPolicy (fun i => (ds i).trial) policy i).book [] (titleRoot .risk) =
  riskQuestion (source ds policy i)

theorem accepted_risk (c : Case P) (v : BookFill.Review P) (out : Report P)
    (matchRisk : reconciled c v out) (msg : Identity.Reply)
    (h : accepted (riskQuestion c) msg) : msg = riskAnswer out := by
  obtain ⟨x,hx,eq⟩ := h
  have hit : bookRisk c = .ok (some x) :=
    risk_result c.payment c.split c.deal c.cut c.facts hx
  have same := Option.some.inj (Except.ok.inj (hit.symm.trans matchRisk.2.2.1))
  exact eq.trans (congrArg (fun z => (⟨titleRoot .risk,riskArgs P,some z⟩ : Identity.Reply)) same)

theorem risk_reply (b : Record String P) (c : Case P) (v : BookFill.Review P) (out : Report P)
    (auth : query b.source [] (titleRoot .risk) = riskQuestion c)
    (matchRisk : reconciled c v out)
    (xs : Lawsuits String P) (y : (planOf (updated b)).Result)
    (w : Witness (planOf (updated b)).model ((planOf (updated b)).view xs) y) :
    reply (updated b) y (titleRoot .risk) = riskAnswer out := by
  have off : titleRoot .risk ≠ BookSuretyPayment.paragraph .suit := by intro bad; cases bad
  have old : query (updated b) [] (titleRoot .risk) = riskQuestion c :=
    (same_query b.source (change b) _ off).symm.trans auth
  have h := answers (updated b) xs y w (titleRoot .risk)
  rw [query_stable _ _ _ off,old] at h
  exact accepted_risk c v out matchRisk _ h
end Rival
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
