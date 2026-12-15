import Audit.AssignmentRiskConsistency
import Audit.FormationTransfer

namespace Obligations.Audit.TransferRisk
open ClaimTransfer Priority Consistency Composition
open Surety (Moment)
variable {P : Type} [DecidableEq P]
abbrev History (P : Type) := AssignmentRiskConsistency.History String P String
abbrev localModel (P : Type) [DecidableEq P] := AssignmentRiskConsistency.model String P String

def apps (P : Type) [DecidableEq P] :
    ParagraphSources.Applications Unit (History P) Unit (Risk String P) where
  number _ := ⟨.succession,10⟩
  part _ := Family.part (localModel P) Projection.identity id
  registered := by
    intro i
    exact .typeArg String (.typeArg P (.arg inferInstance
      (.arg inferInstance (.typeArg String .direct))))

def model (P : Type) [DecidableEq P] :=
  Family.model (apps P).atParagraph (localModel P).admissible (fun _ _ => True)

def assess (h : History P) (paid known : Moment) :=
  (Order.mk (some h.first) h.laterGrants).paymentRisk h.right h.assignor h.payment
    paid h.facts h.complete known

theorem registered (h : History P) (paid known : Moment) (x : Risk String P)
    (got : assess h paid known = .ok (some x)) :
    Witness (model P) ⟨h,paid,known,()⟩ x ∧
    x.earlier = h.first ∧ x.paidTo = h.payment.recipient ∧ x.amountPaid = h.payment.quantity := by
  have ok := AssignmentRiskConsistency.admissible_of_result h paid known x got
  obtain ⟨r,w⟩ := AssignmentRiskConsistency.risk_realizable ⟨h,paid,known,()⟩ ok
  have eq : assess h paid known = .ok (some r) := w.2 () () (.report _) rfl
  have same := Option.some.inj (Except.ok.inj (got.symm.trans eq))
  subst x
  refine ⟨?_,w.1.1,w.1.2.1,w.1.2.2.1⟩
  rw [model,ParagraphSources.Applications.witness_iff,Family.witness_iff]
  exact ⟨trivial,fun _ _ => w⟩

end Obligations.Audit.TransferRisk
