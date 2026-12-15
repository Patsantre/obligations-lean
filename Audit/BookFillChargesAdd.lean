import Audit.BookFillChargesFit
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

def afterTariff := exceptFor remaining accrual
def afterReview := exceptFor afterTariff relief
def afterCharges := exceptFor afterReview interest

theorem wantTariff : remaining accrual := (exact_count ..).mp rfl
theorem wantReview : afterTariff relief :=
  ⟨(exact_count ..).mp rfl,by intro bad; cases bad⟩
theorem wantInterest : afterReview interest :=
  ⟨⟨(exact_count ..).mp rfl,by intro bad; cases bad⟩,by intro bad; cases bad⟩

variable (s : Supply Id Party (fields Id Party V) afterCharges)

noncomputable def withCharges : Supply Id Party (fields Id Party V) remaining :=
  add accrual (tariffItem p q V) (add relief (reviewItem p q V) (add interest (interestItem p q V) s))

theorem with_ready (ok : BookSanctions.valid q) :
    allReady terms xs q.reading (withCharges p q s) ↔ allReady terms xs q.reading s := by
  obtain ⟨t,u,v⟩ := charges_ready (V := V) p q terms xs ok
  unfold withCharges
  rw [add_ready accrual _ _ terms xs q.reading wantTariff (leader_root accrual),
    add_ready relief _ _ terms xs q.reading wantReview (leader_root relief),
    add_ready interest _ s terms xs q.reading wantInterest (leader_root interest),
    and_iff_right t,and_iff_right u,and_iff_right v]

def supported :=
  awards o false = some q.terms.court.accrued.amount ∧ BookSanctions.allowed q (awards o true) ∧
  Witness (DefaultInterestConsistency.model Id Party) q.interest (claimsAt o)

theorem with_fit (ok : BookSanctions.valid q) :
    allFit terms xs q.reading (withCharges p q s) o ↔
      sameBase p q o ∧ supported q o ∧ allFit terms xs q.reading s o := by
  unfold withCharges
  rw [add_fits accrual _ _ terms xs q.reading wantTariff (leader_root accrual),
    add_fits relief _ _ terms xs q.reading wantReview (leader_root relief),
    add_fits interest _ s terms xs q.reading wantInterest (leader_root interest),
    ← and_assoc,charges_fit p q terms xs o ok,interest_fit]
  exact ⟨fun ⟨⟨b,t,u⟩,⟨_,v⟩,h⟩ => ⟨b,⟨t,u,v⟩,h⟩,
    fun ⟨b,⟨t,u,v⟩,h⟩ => ⟨⟨b,t,u⟩,⟨b,v⟩,h⟩⟩

def leftOver (n : Paragraph) :=
  match n with
  | ⟨.security,⟨1,_⟩⟩ | ⟨.security,⟨4,_⟩⟩ | ⟨.liability,⟨3,_⟩⟩ => false
  | _ => unfilled n

theorem count_after :
    (ParagraphReview.paragraphs.filter fun n => leftOver (leader n)).length = 93 ∧
    (roots.filter leftOver).length = 73 := ⟨rfl,rfl⟩

end Obligations.Audit.BookFill
