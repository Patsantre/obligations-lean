import Audit.BookFillOffer
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
open PaymentAllocation
open PartialPerformanceConsistency (partialOffer Outcome)
open DatedPaymentConsistency (datedPayment)
variable (p : ConsecutivePayments Id Party) (b other : Nat) (c : BookPayments.Contract)
variable (terms : Terms) (xs : Lawsuits Id Party) (r : Profile)
  (o : Full (kind V)) (a n : Nat)

theorem refusal_iff :
    fits (refusal p b c V) terms xs r o ↔
      o (.inl .credit) = some (min p.suretyPayment.amount b) ∧
        Witness partialOffer (offer p b c) (o (.inr none)) := by
  constructor
  · rintro ⟨x,h,fit⟩
    have e : o (.inr none) = x := fit (.inr none) _ rfl
    rw [e]
    exact ⟨fit (.inl .credit) _ rfl,h⟩
  rintro ⟨credit,w⟩
  refine ⟨o (.inr none),w,?_⟩
  rintro ((_ | _ | _ | _ | _ | _) | (_ | _)) v hit
  all_goals first | exact credit.trans (Option.some.inj hit) | exact Option.some.inj hit | cases hit

theorem timing_fits (h : read o = record p a b other n) :
    fits (timing p b other c V) terms xs r o := by
  refine ⟨shares (pair p 0 b),(dates p b other c _).mpr rfl,?_⟩
  have fit : ParagraphFields.extendsReport (read o) (fromShares p b other (shares (pair p 0 b))) := by
    rw [h]
    rintro (_|_|_|_|_|_) v hit <;> first | exact Option.some.inj hit | cases hit
  rintro (k|k) v e
  · exact fit k v e
  contradiction

def remaining := exceptFor (exceptFor missing refusalRoot) dateRoot

variable (s : Supply Id Party (kind V) remaining)

noncomputable def plus : Supply Id Party (kind V) missing :=
  add refusalRoot (refusal p b c V) (add dateRoot (timing p b other c V) s)

theorem ready_plus :
    allReady terms xs r (plus p b other c s) ↔ allReady terms xs r s := by
  have h := both_ready (V := V) p b other c terms xs r
  unfold plus
  rw [add_ready (need := missing) refusalRoot _ _ terms xs r rfl (leader_root refusalRoot), add_ready (need := exceptFor missing refusalRoot) dateRoot _ s terms xs r
    ⟨rfl,by intro bad; cases bad⟩ (leader_root dateRoot),and_iff_right h.1,and_iff_right h.2]

theorem fit_plus (h : read o = record p a b other n) :
    allFit terms xs r (plus p b other c s) o ↔
      Witness partialOffer (offer p b c) (o (.inr none)) ∧ allFit terms xs r s o := by
  have e : o (.inl .credit) = some (min p.suretyPayment.amount b) := congrFun h .credit
  unfold plus
  rw [add_fits (need := missing) refusalRoot _ _ terms xs r rfl (leader_root refusalRoot),add_fits (need := exceptFor missing refusalRoot) dateRoot _ s terms xs r
    ⟨rfl,by intro bad; cases bad⟩ (leader_root dateRoot),refusal_iff,and_iff_right e,
    and_iff_right (timing_fits p b other c terms xs r o a n h)]

end Obligations.Audit.BookFill
