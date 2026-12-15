import Audit.BookPriorityLedger
namespace Obligations.Audit.BookPriority
open BookFill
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


/-- Одно решение вопроса о выборе нормы для всех списков исков.
Численная запись по остальным полям может зависеть от списка. -/
theorem priority105 (ord : b ≤ a) :
    (∀ u, histories cut day u → ∀ js ks,
      completeTest (location p cut day D) (BookColumns.plan R W) r u js ks) ↔
    matchesLast p out b ∧ ∃ z, Witness (general partialOffer check311) (offer p b c) z ∧
      ∀ files : Lawsuits Id Party,
        allReady terms files r s ∧
        ∃ n, (lo amount (summaryOf out cut day files) ≤ n ∧ n ≤ hi amount (summaryOf out cut day files)) ∧
          ∃ obj : Full (kind V), read obj = record p a b other n ∧
            obj (.inr none) = z.getD .outside311 ∧ allFit terms files r s obj := by
  rw [seven_all _ _ _ _ _ _ _ _ _ _ _ _ ord]
  apply and_congr_right
  intro _
  constructor
  · intro h
    obtain ⟨z,w,hz⟩ := (ledger_exact p b c _).mpr rfl
    refine ⟨z,w,fun files => ?_⟩
    obtain ⟨ready,m,range,obj,e,answer,fit⟩ := h files
    exact ⟨ready,m,range,obj,e,((right p b c _).mp answer).trans hz.symm,fit⟩
  rintro ⟨z,w,h⟩ files
  obtain ⟨ready,m,range,obj,e,hz,fit⟩ := h files
  exact ⟨ready,m,range,obj,e,(projection _ _).mpr ⟨z,w,hz.symm⟩,fit⟩

end Obligations.Audit.BookPriority
