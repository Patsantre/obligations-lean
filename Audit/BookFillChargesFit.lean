import Audit.BookFillCharges
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
  (p : ConsecutivePayments Id Party) (q : BookSanctions.Case Id Party)
  (terms : Terms) (xs : Lawsuits Id Party)
variable (o : Full (fields Id Party V))
open ParagraphFields (extendsReport)

def awards (k : Bool) : Option Nat := o (.inr (some (.inl k)))
def claimsAt : Damages.DefaultInterest.Claims Id Party := o (.inr (some (.inr none)))
def sameBase := o (.inl .credit) = implied p q

theorem line_iff (f : Bool → Option (Option Nat)) :
    extendsReport o (chargeLine p q V f) ↔ sameBase p q o ∧ extendsReport (awards o) f := by
  constructor
  · intro h
    exact ⟨h (.inl .credit) _ rfl,fun k => h (.inr (some (.inl k)))⟩
  rintro ⟨base,fit⟩ ((_ | _ | _ | _ | _ | _) | (_ | (k | k))) v e
  all_goals first | exact Eq.trans base (Option.some.inj e) | exact fit k v e | cases e

theorem charges_fit (ok : BookSanctions.valid q) :
    (fits (tariffItem p q V) terms xs q.reading o ∧ fits (reviewItem p q V) terms xs q.reading o) ↔
      sameBase p q o ∧ awards o false = some q.terms.court.accrued.amount ∧
        BookSanctions.allowed q (awards o true) := by
  constructor
  · rintro ⟨⟨u,_,left⟩,⟨v,w,right⟩⟩
    obtain ⟨base,paid⟩ := (line_iff p q o (BookFine.source q u)).mp left
    obtain ⟨_,read⟩ := (line_iff p q o (BookFine.reviewed q v)).mp right
    have e : awards o true = v := read true _ rfl
    refine ⟨base,read false _ rfl,?_,(BookFine.document_exact q ok _).mp (fun y h => paid true y h)⟩
    rw [e]
    exact w.1
  rintro ⟨base,eq,choice⟩
  refine ⟨⟨some q.terms.court.accrued,BookSanctions.tariff_ok q ok,
      (line_iff p q o _).mpr ⟨base,?_⟩⟩,
    ⟨awards o true,BookSanctions.decision q (awards o true) choice,
      (line_iff p q o _).mpr ⟨base,?_⟩⟩⟩
  · rintro (_|_) v hit
    · exact eq.trans (Option.some.inj hit)
    exact (BookFine.document_exact q ok _).mpr choice.2 v hit
  · rintro (_|_) v hit
    · exact eq.trans (Option.some.inj hit)
    exact Option.some.inj hit

theorem interest_fit :
    fits (interestItem p q V) terms xs q.reading o ↔
      sameBase p q o ∧ Witness (DefaultInterestConsistency.model Id Party) q.interest (claimsAt o) := by
  constructor
  · rintro ⟨v,w,fit⟩
    have e : claimsAt o = v := fit (.inr (some (.inr none))) _ rfl
    rw [e]
    exact ⟨fit (.inl .credit) _ rfl,w⟩
  rintro ⟨base,w⟩
  refine ⟨claimsAt o,w,?_⟩
  rintro ((_ | _ | _ | _ | _ | _) | (_ | (_ | (_|_)))) v h
  all_goals first | exact Eq.trans base (Option.some.inj h) | exact Option.some.inj h | cases h

end Obligations.Audit.BookFill
