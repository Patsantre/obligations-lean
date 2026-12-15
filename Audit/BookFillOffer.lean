import Audit.BookFillAdd
import Audit.BookPaymentRun
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
open PaymentAllocation
open PartialPerformanceConsistency (partialOffer Outcome)
open DatedPaymentConsistency (datedPayment)
variable (p : ConsecutivePayments Id Party) (b other : Nat) (c : BookPayments.Contract)

def kind (V : X → Type) : Option X → Type
  | none => Outcome
  | some k => V k

def whenPaid : Moment := ⟨p.suretyPayment.day,0⟩
def file := BookPayments.input c ⟨whenPaid p,whenPaid p⟩ ⟨b,other⟩
  ⟨whenPaid p,p.suretyPayment.amount,.atPayment .first⟩

def offer : Assessment PartialPerformanceConsistency.History Unit :=
  ⟨⟨c.basis .first,⟨b,min p.suretyPayment.amount b⟩⟩,whenPaid p,whenPaid p,()⟩

def refusalRoot : Paragraph := ⟨.notion,1⟩
def dateRoot : Paragraph := ⟨.performance,7⟩

def refusal (V : X → Type) : Item Id Party (kind V) refusalRoot :=
  ⟨whenPaid p,whenPaid p,PUnit.unit,fun _ => (offer p b c).history,fun x k =>
    match k with
    | .inl .credit => some (some (offer p b c).history.offer.offered)
    | .inr none => some x
    | _ => none⟩

def timing (V : X → Type) : Item Id Party (kind V) dateRoot :=
  ⟨whenPaid p,whenPaid p,PUnit.unit,fun _ => (BookPayments.dated (file p b other c)).history,fun x k =>
    match k with
    | .inl field => fromShares p b other x field
    | .inr _ => none⟩

theorem dated_ok : BookPayments.valid (file p b other c) :=
  (admissible (pair p 0 b) other (clock p 0 b)).2

theorem dates (x : Amounts) :
    Witness datedPayment (BookPayments.dated (file p b other c)) x ↔ x = shares (pair p 0 b) :=
  (BookPayments.schedule _ _).trans (allocation (pair p 0 b) other (clock p 0 b) x)

variable (terms : Terms) (xs : Lawsuits Id Party) (r : Profile)

theorem both_ready :
    ready (refusal p b c V) terms xs r ∧ ready (timing p b other c V) terms xs r := by
  refine ⟨⟨clock p 0 b,?_⟩,⟨BookPayments.dated_ok _ (dated_ok p b other c),?_⟩⟩
  all_goals intro x y _ _ eq; change x = y at eq; rw [eq]

end Obligations.Audit.BookFill
