import Obligations.Confusion
import Obligations.Consistency

namespace Obligations.Audit.BondConfusionConsistency
open Confusion Consistency
open Surety (Moment)

private def issuer [DecidableEq P] (b : Bond P) (cut : Moment) (o : BondPosition P) :=
  let debtor := b.principal.chain.base.claim.debtor
  if o.owner = debtor then none else
    Money.paymentDuty debtor o.owner id (if b.principal.dueDay < cut.day then o.principalBalance else 0)

private def security [DecidableEq P] (b : Bond P) (o : BondPosition P) :=
  if o.owner = b.surety.surety ∨ o.owner = b.principal.chain.base.claim.debtor then none
  else Money.paymentDuty b.surety.surety o.owner id o.coveredDue

theorem claims_of_position [DecidableEq P] (b : Bond P) (cut : Moment) (d : Surety.DemandFacts)
    (o : BondPosition P) (read : b.atTime cut d = .ok o) :
    o.againstIssuer = issuer b cut o ∧ o.againstSurety = security b o := by
  simp only [Bond.atTime,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at read
  repeat' first | split at read | contradiction
  all_goals cases read
  all_goals simp_all [issuer,security]
  all_goals rw [if_neg (by omega)]

inductive Respondent where | issuer | surety

def model (P : Type) [DecidableEq P] :
    Model (Bond P × Surety.DemandFacts) Unit Unit Respondent (Option (Obligation P Nat)) (BondPosition P) where
  admissible a := ∃ o, a.history.1.atTime a.cut a.history.2 = .ok o
  possible a o := a.history.1.atTime a.cut a.history.2 = .ok o ∧
    o.againstIssuer = issuer a.history.1 a.cut o ∧ o.againstSurety = security a.history.1 o
  derives a _ r v := ∃ o, a.history.1.atTime a.cut a.history.2 = .ok o ∧
    v = match r with | .issuer => o.againstIssuer | .surety => o.againstSurety
  satisfies o r v := v = match r with | .issuer => o.againstIssuer | .surety => o.againstSurety
  gap _ _ := False

theorem bond_realizable [DecidableEq P] : JointlyRealizable (model P) := by
  intro a ⟨o,read⟩
  refine ⟨o,⟨read,claims_of_position _ _ _ _ read⟩,?_⟩
  intro _ r v ⟨other,h,f⟩
  cases Except.ok.inj (h.symm.trans read)
  exact f

end Obligations.Audit.BondConfusionConsistency
