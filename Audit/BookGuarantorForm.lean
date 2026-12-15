import Audit.BookForfeitFinal
namespace Obligations.Audit.BookGuarantor
open Surety
variable {K P : Type} [DecidableEq K] [DecidableEq P]

def identified (t : Terms K P) : Prop :=
  match t.scope with
  | .undetermined => False
  | .specified _ => True
  | .allExistingAndFuture => t.formation = .byLaw true ∨
      (t.business = true ∧ ∃ n, t.totalPaymentLimit = some n)

def formed (t : Terms K P) :=
  t.debtor ≠ t.surety ∧ t.creditor ≠ t.surety ∧ t.creditor ≠ t.debtor ∧
  (t.formation = .writtenAgreement ∨ t.formation = .writtenOfferAccepted ∨
    t.formation = .byLaw true) ∧ identified t

theorem form_iff (t : Terms K P) : t.check = .ok () ↔ formed t := by
  by_cases same : t.debtor = t.surety ∨ t.creditor = t.surety ∨ t.creditor = t.debtor
  · have no : ¬ formed t := fun ⟨a,b,c,_⟩ => same.elim a (fun h => h.elim b c)
    simp [Terms.check,same,no,bind,Except.bind,pure,Except.pure]
  simp only [not_or] at same
  obtain ⟨a,b,c⟩ := same
  cases h : t.formation <;>
    simp [Terms.check,a,b,c,h,formed,bind,Except.bind,pure,Except.pure]
  all_goals try cases ‹Bool›
  all_goals cases s : t.scope <;>
    simp [s,identified,h,bind,Except.bind,pure,Except.pure]
  all_goals cases e : t.totalPaymentLimit <;> cases f : t.business <;>
    simp [e,f] <;> decide

theorem selection (t : Terms K P) (k : K) (a b : P) :
    t.selects k a b = true ↔ a = t.debtor ∧ b = t.creditor ∧
      (t.scope = .specified k ∨ t.scope = .allExistingAndFuture) := by
  cases e : t.scope <;> simp [Terms.selects,e,and_assoc]

end Obligations.Audit.BookGuarantor
