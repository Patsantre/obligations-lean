import Audit.BookSuretyRange
namespace Obligations.Audit.BookSuretyPayment
open Consistency Composition PaymentAllocation PaymentConsistency PaymentDischargeConsistency
open Surety SuretyConsistency
open Paragraphs RegistryIdentity BookReadings BookChronology
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (out : PostedPayments Id Party)
  (a b other : Nat) (cut : Moment) (day amount : Nat)
local notation "A" => addr p cut day
local notation "T" => table p out a b other cut day amount
local notation "H₁" => pair p a b
variable (xs : Lawsuits Id Party) (r : Profile)
open ParagraphFields (extendsReport)

theorem works_exact (ord : b ≤ a) :
    works A (BookColumns.plan A T) (histories cut day) r ↔ matchesLast p out b := by
  constructor
  · rintro ⟨_,all⟩
    obtain ⟨⟨o,rows⟩,w⟩ := all (assess (stamp cut day ([] : Lawsuits Id Party)) r) ⟨rfl,rfl⟩
    exact ((exact_result p out a b other cut day amount [] r ord o).mp ⟨rows,w⟩).1
  intro ok
  rw [BookColumns.compatible]
  intro u h
  rw [show u = stamp cut day u.history from h]
  refine ⟨valid p out a b other cut day amount u.history r ord,?_⟩
  let t := summaryOf out cut day u.history
  have v := (endpoints cut day amount t (summary_ok out cut day u.history).2).1
  obtain ⟨o,rows,w⟩ : ∃ o, possible p out a b other cut day amount u.history r o :=
    ⟨_,(exact_result p out a b other cut day amount u.history r ord _).mpr ⟨ok,_,v,rfl⟩⟩
  exact ⟨o,(BookColumns.joint A T _ r o).mp (RegistryIdentity.extract A _ _ _ (o,rows) w)⟩

def project (o : Ledger) : BookChronology.Sheet
  | .credit => o .credit
  | .excess => o .excess
  | .repeated => o .repeated
  | .surviving => o .surviving

variable (run : p.post = .ok out)
    (before : due p p.opening = .ok a) (after : due p (first p) = .ok b) (ord : b ≤ a)

theorem last : matchesLast p out b := by
  rw [computed p out a b run before after]
  unfold matchesLast
  dsimp only [finish]
  rw [List.getLast?_concat]
  rfl

theorem preserving (o : Ledger) :
    possible p out a b other cut day amount xs r o ↔
      accepted p out a b cut day amount xs r (project o) ∧
      o .closing = some (b - min p.suretyPayment.amount b) ∧ o .untouched = some other := by
  rw [exact_result p out a b other cut day amount xs r ord o,
    identical,actual_range p out a b cut day amount run before after ord]
  have ok := last p out a b run before after
  have eq : out.toPaymentSplit = posted p a b := by rw [computed p out a b run before after]; rfl
  rw [eq]
  constructor
  · rintro ⟨_,n,w,rfl⟩
    refine ⟨⟨n,(range ..).mp w,?_⟩,rfl,rfl⟩
    funext k
    cases k <;> rfl
  rintro ⟨⟨n,bounds,matchOld⟩,closingOK,otherOK⟩
  refine ⟨ok,n,(range ..).mpr bounds,?_⟩
  funext k
  cases k
  · exact congrFun matchOld .credit
  · exact congrFun matchOld .excess
  · exact congrFun matchOld .repeated
  · exact closingOK
  · exact otherOK
  · exact congrFun matchOld .surviving

end Obligations.Audit.BookSuretyPayment
