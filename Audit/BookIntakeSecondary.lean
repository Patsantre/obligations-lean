import Audit.BookIntakePriority
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


variable (a : Assessment (SubsidiaryBalanceConsistency.History String Party) Unit)

def secondaryTest :=
  let c := a.history.book
  let cut := a.cut
  let known := a.knownThrough
  let payments := a.history.payments
  decide ((c.ledger.rows cut known).toOption = some payments ∧ c.completeThrough.before cut = false ∧
    c.basis.id = c.ledger.ref.basis ∧ cut.before c.effective = false ∧
    (Subsidiary.established c.applies known c.basis.id).toOption = some true ∧
    (c.demandedPortion payments (c.ledger.outstanding payments cut) cut known).toOption = some a.history.called ∧
    (c.direct payments cut known).toOption = some a.history.accessible)

theorem secondary_exact (common : a.history.book.procedure = .common) :
    secondaryTest a = true ↔ (SubsidiaryBalanceConsistency.model String Party Nat).admissible a := by
  simp only [secondaryTest,decide_eq_true_iff,ok_option]
  constructor
  · rintro ⟨r,t,b,e,v,p⟩
    refine ⟨r,t,b,e,v,?_,fun _ => p⟩
    intro f h
    simp [common] at h
  rintro ⟨r,t,b,e,v,_,p⟩
  exact ⟨r,t,b,e,v,p (by intro f; simp [common])⟩

end Obligations.Audit.BookFill.Intake
