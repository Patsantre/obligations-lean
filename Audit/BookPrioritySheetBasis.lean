import Audit.BookChoiceGroupsTogether
import Audit.BookPriorityLedger
namespace Obligations.Audit.BookPrioritySheet
open Consistency Composition BookFill BookFill.ChargeTests BookPriority
open PartialPerformanceConsistency
open AccordDischargeConsistency (Stage Reading)

structure Basis where
  special : Bool
  nature : Bool
  permitsPart : Bool
  deriving DecidableEq

structure Limits where
  special : Bool
  nature : Bool
  third : Bool
  publicHarm : Bool
  deriving DecidableEq

/-- Флаг относится только к предложению в данном примере. -/
def contract (b : Basis) : BookPayments.Contract :=
  { BookPaymentLiabilityTests.c with basis := fun _ =>
    ⟨b.special = true,b.nature = true,fun src p =>
      b.permitsPart = true ∧ src = .terms ∧ p.due = 1500 ∧ p.offered = 1000⟩ }

def question (b : Basis) := offer limited 1500 (contract b)

def appliesPart (b : Basis) := !b.special && !b.nature
def appliesAccord (l : Limits) := !l.special && !l.nature && !l.third && !l.publicHarm

noncomputable def rule (l : Limits) :=
  accordSource (l.special = true) (l.nature = true) (l.third = true) (l.publicHarm = true)

theorem partScope (b : Basis) :
    check311 (question b) = .chosen .obligations ↔ appliesPart b = true := by
  rw [scope311]
  change (¬b.special = true) ∧ (¬b.nature = true) ↔ _
  simp [appliesPart]

theorem accordScope (l : Limits) : rule l = .chosen .obligations ↔ appliesAccord l = true := by
  rw [rule,accord_allowed]
  simp [appliesAccord,and_assoc]

def answer (b : Basis) : Option Outcome :=
  if appliesPart b then
    some (if b.permitsPart then .acceptanceRequired else .refusalAllowed)
  else none

theorem payment (b : Basis) (x : Outcome) (hx : Witness partialOffer (question b) x) :
    answer b = (if appliesPart b then some x else none) ∧
    (¬ appliesPart b = true → x = .outside311) := by
  have act := partScope b
  have size : (question b).history.offer.IsPart := by
    change 0 < 1000 ∧ 1000 < 1500
    decide
  have ex : (∃ src, (question b).history.enrichment.permits src (question b).history.offer) ↔
      b.permitsPart = true := by
    exact ⟨fun ⟨_,h⟩ => h.1,fun h => ⟨.terms,h,rfl,rfl,rfl⟩⟩
  by_cases h : appliesPart b = true
  · have on := (scope311 _).mp (act.mpr h)
    refine ⟨?_,fun no => False.elim (no h)⟩
    rw [answer,if_pos h,if_pos h]
    cases x with
    | outside311 => exact (hx.1 ⟨on,size⟩).elim
    | refusalAllowed =>
      have no : ¬b.permitsPart = true := fun yes =>
        let ⟨src,a⟩ := ex.mpr yes
        hx.1.2.2 src a
      rw [if_neg no]
    | acceptanceRequired => rw [if_pos (ex.mp hx.1.2.2)]
  exact ⟨by rw [answer,if_neg h,if_neg h],fun _ => (narrowed _ (mt act.mp h) _).mp hx⟩

theorem paymentExact (b : Basis) (x : Outcome) (hx : Witness partialOffer (question b) x)
    (y : Option Outcome) :
    Witness (general partialOffer check311) (question b) y ∧ y.getD .outside311 = x ↔
      y = answer b := by
  have eq := (payment b x hx).1
  rw [eq]
  cases y with
  | none =>
    rw [displaced,Ne,partScope]
    split
    · simp_all
    next h => exact iff_of_true ⟨h,((payment b x hx).2 h).symm⟩ rfl
  | some y =>
    rw [selected,partScope]
    split
    next h =>
      exact ⟨fun ⟨_,e⟩ => congrArg some e,fun he =>
        by cases he;exact ⟨⟨h,hx⟩,rfl⟩⟩
    next h => simp [h]

end Obligations.Audit.BookPrioritySheet
