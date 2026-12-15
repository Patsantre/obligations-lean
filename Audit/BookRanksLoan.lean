import Audit.BookRanksSources
import Audit.BookPrioritySearch
import Obligations.PlaceOfPerformance
namespace Obligations.Audit.BookRanks
open Consistency Composition

open ProperPerformanceConsistency PlaceOfPerformance
variable {P A L : Type} (o : Obligation P A) (address : P → L)

/-- С. 38. Место возврата наличного займа. Порядок поиска — гл. 1 § 2.
Здесь проверяется только место, остальные параметры исполнения фиксированы. -/
def lookup (l : BookPriority.Level) : BookPriority.Status :=
  if l = .obligations then .applicable else .absent

def cash (custom : Option L) : Sources (fun _ : Unit => L)
  | _, .statute =>
    if BookPriority.search lookup (BookPriority.route .namedContract) = .chosen .obligations
    then some (initialPlace o address .cash none) else none
  | _, .custom => custom
  | _, _ => none

variable (custom : Option L)

theorem venue (place : L) :
    (rules (cash o address custom)).Proper (fun _ => place) ↔ place = address o.creditor := by
  rw [proper_exact]
  constructor
  · intro h
    exact h () .statute _ ⟨rfl,.inl rfl⟩
  rintro rfl _ src v ⟨e,primary|no⟩
  · cases src <;> cases primary <;> cases e <;> rfl
  have bad := no .statute rfl
  cases bad

def proposal (place : L) :
    Assessment (History Unit (Sigma (fun _ : Unit => L)) (Unit → L)) Unit :=
  ⟨⟨rules (cash o address custom),fun _ => place⟩,⟨0,0⟩,⟨0,0⟩,()⟩

theorem loan_result (place : L) (v : Verdict) :
    Witness performance (proposal o address custom place) v ↔
      (v = .proper ∧ place = address o.creditor) ∨ (v = .improper ∧ place ≠ address o.creditor) := by
  have cov : Covered (rules (cash o address custom)) :=
    (covered_exact _).mpr (fun _ => ⟨.statute,_,rfl⟩)
  have read (x : Verdict) (h : Witness performance (proposal o address custom place) x) :
      (x = .proper ∧ place = address o.creditor) ∨ (x = .improper ∧ place ≠ address o.creditor) := by
    have e := (meetsSources_iff (proposal o address custom place).history).trans
      (venue o address custom place)
    cases x with
    | proper => exact .inl ⟨rfl,e.mp h.1.2⟩
    | improper => exact .inr ⟨rfl,mt e.mpr h.1⟩
    | undetermined => exact False.elim (h.1.1 cov)
  refine ⟨read v,?_⟩
  obtain ⟨x,h⟩ := performance_realizable (proposal o address custom place) rfl
  intro hv
  have eq : v = x := by
    rcases hv with ⟨rfl,p⟩|⟨rfl,p⟩ <;> rcases read x h with ⟨rfl,q⟩|⟨rfl,q⟩ <;> first | rfl | contradiction
  exact eq.symm ▸ h

theorem debtor_place (different : address o.debtor ≠ address o.creditor) :
    Witness performance (proposal o address (some (address o.debtor)) (address o.debtor)) .improper :=
  (loan_result ..).mpr (.inr ⟨rfl,different⟩)

end Obligations.Audit.BookRanks
