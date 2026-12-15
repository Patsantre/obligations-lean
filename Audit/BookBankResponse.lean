import Audit.BookBankEvents
import Audit.GuaranteeResponseConsistency
import Audit.GuaranteeLossConsistency
namespace Obligations.Audit.BookBank
open Consistency Composition IndependentGuarantee
open Surety (Moment)
variable {P : Type} [DecidableEq P]
variable (l : Ledger P)

open GuaranteeResponse GuarantorLiability
open BeneficiaryLiability (Shares)

def start : Moment := ⟨l.day+3,2⟩
def resume : Moment := ⟨l.day+4,0⟩
def finalDay : Moment := ⟨l.day+9,3⟩

def procedure : Proceedings String P :=
  let check : GuaranteeResponse.Evidence String :=
    ⟨.eventAbsent (terms l).callEvent,some (arrived l),some true⟩
  let pause : Hold String := ⟨start l,.until (resume l),[check],none,none⟩
  ⟨l.contract.id,l.contract.request,[],some pause,[]⟩

def bankRight : Obligation P (Transfer String) :=
  ⟨l.contract.bank,l.beneficiary,.perform ⟨.money "RUB",charged l⟩⟩

@[noinline, nospecialize] private def routing {K : Type} [DecidableEq K]
    (g : Variation.File K P) (proc : Proceedings K P) (t : Moment) :=
  GuaranteeResponse.handle g proc t

@[noinline, nospecialize] private def evaluateLiability {K : Type} [DecidableEq K]
    (g : Variation.File K P) (proc : Proceedings K P) (doc : GuarantorLiability.Evidence K P)
    (rates : Interest) (t : Moment) :=
  GuarantorLiability.assess g proc doc rates t

def phase (time : Moment) := routing (file l false) (procedure l) time

def holdCase (time : Moment) (r : Examination.Report String P) (s : Suspension String) :
    Assessment (GuaranteeResponseConsistency.HoldCase String P) Unit :=
  ⟨⟨r,s,bankRight l⟩,time,time,()⟩

def observed (time : Moment) (action : Route String P) :=
  ∃ r s, phase l time = .ok (some ⟨r,some s,action⟩) ∧
    GuaranteeResponseConsistency.holdModel.admissible (holdCase l time r s) ∧
    disposition r (some s) = action

def decision (time : Moment) (action : Route String P) :=
  ∃ r s, phase l time = .ok (some ⟨r,some s,action⟩) ∧
    Witness GuaranteeResponseConsistency.holdModel (holdCase l time r s) action

theorem hold_read (time : Moment) (action : Route String P) (valid : observed l time action) :
    decision l time action := by
  obtain ⟨r,s,read,ok,eq⟩ := valid
  obtain ⟨v,w⟩ := GuaranteeResponseConsistency.hold_realizable _ ok
  have matchResult : v = action := w.2 () () (.recorded action) eq
  subst v
  exact ⟨r,s,read,w⟩

def record : GuarantorLiability.Evidence String P :=
  {guarantee := l.contract.id,demand := l.contract.request,cash := "RUB",
   timing := {firstLate := some (resume l).day.succ}}

def damages (rates : Interest) :=
  evaluateLiability (file l true) (procedure l) (record l) rates (finalDay l)

def liabilityCase (v : Award String P) :
    Assessment GuaranteeResponseConsistency.Liability.Account Unit :=
  ⟨⟨v.interest,v.sameDelayLoss,v.otherLoss,none,.unresolved,v.satisfied⟩,finalDay l,finalDay l,()⟩

def separate (v : Award String P) :=
  v.performance = duty l true ∧ v.penalty = 0 ∧ v.satisfied = 0 ∧
  v.grossLiability = max v.interest v.sameDelayLoss + v.otherLoss ∧
  v.additional = Money.paymentDuty l.contract.bank l.beneficiary
    (Transfer.mk (.money "RUB")) v.grossLiability

theorem charge_read (v : Award String P) (facts : separate l v) :
    Witness GuaranteeResponseConsistency.Liability.chargeModel (liabilityCase l v)
      (v.grossLiability,v.grossLiability) := by
  obtain ⟨⟨n,m⟩,w⟩ := GuaranteeResponseConsistency.Liability.charge_realizable (liabilityCase l v) trivial
  have equal : n = v.grossLiability := by
    have result : n = min (max v.interest v.sameDelayLoss + v.otherLoss)
        (max v.interest v.sameDelayLoss + v.otherLoss) ∨
        n = max v.interest v.sameDelayLoss + v.otherLoss := w.1.1
    rw [facts.2.2.2.1]
    simp at result
    exact result
  have rest : m = n - v.satisfied := w.1.2
  rw [facts.2.2.1,Nat.sub_zero] at rest
  rw [rest,equal] at w
  exact w

/-- Предельные расходы после установленного возмещения банку.
Собственные расходы поручителя по основному долгу в них не входят. -/
def pockets : Shares := ⟨borne l,reimburse l,0⟩

def lossCase (loss : Nat) (proved : Option Shares) : Assessment GuaranteeLossConsistency.History Unit :=
  ⟨⟨pockets l,loss,proved⟩,finalDay l,finalDay l,()⟩

theorem losses (loss : Nat) (proved : Option Shares) (bound : loss ≤ l.contract.paid)
    (verified : ∀ s, proved = some s → GuaranteeLossConsistency.feasible (pockets l) loss s) :
    ∃ s, Witness GuaranteeLossConsistency.model (lossCase l loss proved) s ∧
      s.bank + s.principal = loss ∧ s.surety = 0 := by
  have paid := (covered l).2.1
  obtain ⟨s,w⟩ := GuaranteeLossConsistency.loss_realizable (lossCase l loss proved)
    ⟨by change loss ≤ borne l + reimburse l + 0; omega,verified⟩
  have total : s.bank + s.principal + s.surety = loss := w.1.1.1
  have no : s.surety ≤ 0 := w.1.1.2.2.2
  exact ⟨s,w,by omega,by omega⟩

end Obligations.Audit.BookBank
