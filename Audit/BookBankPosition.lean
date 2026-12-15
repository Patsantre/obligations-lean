import Audit.BookBankResponse
namespace Obligations.Audit.BookBank
open Consistency Composition IndependentGuarantee
open Surety (Moment)
variable {P : Type} [DecidableEq P]
open GuaranteeResponse GuarantorLiability
variable (l : Ledger P)

def endings : List Termination.Fact :=
  if 0 < limit l ∧ limit l ≤ l.contract.paid then [⟨.statutory .paid,.exact (paidAt l)⟩] else []

def access := Termination.accessAt (endings l) false false true

def endCase : Assessment GuaranteeTerminationConsistency.History Unit :=
  ⟨⟨endings l,false,false,true⟩,cut l,cut l,()⟩

def position : Termination.Position String P :=
  let report : Termination.Report String P :=
    ⟨l.contract.id,l.contract.bank,l.principal,cut l,access l,endings l,
      Termination.firstEvents (endings l),false,[]⟩
  ⟨report,.complete (sent l) (arrived l),duty l true⟩

theorem termination_read :
    Witness GuaranteeTerminationConsistency.model (endCase l)
      ((position l).guarantee.newDemands,(position l).guarantee.first) := by
  obtain ⟨v,w⟩ := GuaranteeTerminationConsistency.termination_realizable (endCase l) trivial
  have matchReport : v = ((position l).guarantee.newDemands,(position l).guarantee.first) := by
    have read := w.2 () () (.computed (access l) (Termination.firstEvents (endings l))) ⟨rfl,rfl⟩
    exact Prod.ext read.1 read.2
  rw [matchReport] at w
  exact w

theorem exhausted (positive : 0 < limit l) :
    access l = .closed ↔ limit l ≤ l.contract.paid := by
  by_cases le : limit l ≤ l.contract.paid <;>
    simp [access,Termination.accessAt,endings,positive,le,List.isEmpty]

variable (candidate : P) (rates : Interest) (v : Award String P)

def inspected :=
  evidence l candidate ∧ 0 < charged l ∧
  (∀ posted, exposure l posted = .ok (some (scheduled l posted))) ∧
  Termination.position (file l true) l.contract.request (cut l) = .ok (position l) ∧
  observed l (start l) (.suspended (bankRight l) (resume l)) ∧
  observed l (resume l) (.payAfterHold (bankRight l)) ∧
  damages l rates = .ok v ∧ separate l v

def coherent :=
  inspected l candidate rates v ∧ events l candidate ∧
  (∀ posted, demanded l posted) ∧
  decision l (start l) (.suspended (bankRight l) (resume l)) ∧
  decision l (resume l) (.payAfterHold (bankRight l)) ∧
  Witness GuaranteeTerminationConsistency.model (endCase l)
    ((position l).guarantee.newDemands,(position l).guarantee.first) ∧
  (access l = .closed ↔ limit l ≤ l.contract.paid) ∧
  Witness GuaranteeResponseConsistency.Liability.chargeModel (liabilityCase l v)
    (v.grossLiability,v.grossLiability) ∧ reimbursement l ∧
  ∀ loss proved, loss ≤ l.contract.paid →
    (∀ s, proved = some s → GuaranteeLossConsistency.feasible (pockets l) loss s) →
    ∃ s, Witness GuaranteeLossConsistency.model (lossCase l loss proved) s ∧
      s.bank + s.principal = loss ∧ s.surety = 0

theorem coherent_iff : coherent l candidate rates v ↔ inspected l candidate rates v := by
  refine ⟨And.left,fun yes => ?_⟩
  obtain ⟨ev,pos,ex,_,one,two,_,own⟩ := id yes
  have positive : 0 < limit l := Nat.lt_of_lt_of_le pos (Nat.min_le_left ..)
  exact ⟨yes,events_read l candidate ev,fun b => demand_read l b (ex b),
    hold_read l _ _ one,hold_read l _ _ two,termination_read l,exhausted l positive,
    charge_read l v own,covered l,losses l⟩

theorem award_unique (other : Award String P)
    (left : coherent l candidate rates v) (right : coherent l candidate rates other) : v = other :=
  Except.ok.inj (left.1.2.2.2.2.2.2.1.symm.trans right.1.2.2.2.2.2.2.1)

end Obligations.Audit.BookBank
