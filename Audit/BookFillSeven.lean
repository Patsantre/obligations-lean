import Audit.BookFillOfferFit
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
variable [DecidableEq Id] [DecidableEq Party] (out : PostedPayments Id Party)
  (cut : Moment) (day amount : Nat) (s : Supply Id Party (kind V) remaining)
local notation "D" => rest terms (plus p b other c s)
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p out a b other cut day amount D

theorem seven_ready (ord : b ≤ a) :
    validAt R (BookColumns.plan R W) (stamp cut day xs) r ↔ allReady terms xs r s := by
  rw [valid_whole _ _ _ _ _ _ _ _ _ _ _ ord,ready_iff,ready_plus]

theorem seven_output (ord : b ≤ a) :
    (∃ rows, Witness (registry R (BookColumns.plan R W) (fun _ => True)) (assess (stamp cut day xs) r) (o,rows)) ↔
      (matchesLast p out b ∧ ∃ n, (lo amount (summaryOf out cut day xs) ≤ n ∧
        n ≤ hi amount (summaryOf out cut day xs)) ∧ read o = record p a b other n) ∧
      Witness partialOffer (offer p b c) (o (.inr none)) ∧ allFit terms xs r s o := by
  rw [whole_output _ _ _ _ _ _ _ _ _ _ _ ord,fits_iff]
  constructor
  · rintro ⟨h,fit⟩
    obtain ⟨m,_,e⟩ := h.2
    exact ⟨h,(fit_plus p b other c terms xs r o a m s e).mp fit⟩
  rintro ⟨h,fit⟩
  obtain ⟨m,_,e⟩ := h.2
  exact ⟨h,(fit_plus p b other c terms xs r o a m s e).mpr fit⟩

theorem seven_all (ord : b ≤ a) :
    (∀ u, histories cut day u → ∀ js ks,
      completeTest (location p cut day D) (BookColumns.plan R W) r u js ks) ↔
    matchesLast p out b ∧ ∀ files : Lawsuits Id Party,
      allReady terms files r s ∧
      ∃ n, (lo amount (summaryOf out cut day files) ≤ n ∧ n ≤ hi amount (summaryOf out cut day files)) ∧
        ∃ o : Full (kind V), read o = record p a b other n ∧
          Witness partialOffer (offer p b c) (o (.inr none)) ∧ allFit terms files r s o := by
  rw [all105 _ _ _ _ _ _ _ _ _ r ord]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro files
  rw [ready_iff,ready_plus]
  apply and_congr_right
  intro _
  apply exists_congr
  intro m
  apply and_congr_right
  intro _
  unfold together
  apply exists_congr
  intro z
  apply and_congr_right
  intro eq
  rw [fits_iff,fit_plus p b other c terms files r z a m s eq]

end Obligations.Audit.BookFill
