import Audit.BookPaymentTotals

namespace Obligations.Audit.BookPayments
open Consistency Composition PaymentAllocation PaymentConsistency PaymentDischargeConsistency
open PerformanceTerm DatedPaymentConsistency Paragraphs RegistryIdentity BookReadings
open PartialPerformanceConsistency (partialOffer)
open Surety (Moment)
open PaymentHistoryConsistency (Receipt PaymentTrace)
open PaymentDirectionConsistency (admissible_of_credit)

variable (c : Contract) (h : Horizon) (clock : h.known.before h.cut = false)
  (start : Moment) (xs : List Transfer)

theorem fromTrace (a last : State)
    (ord : PaymentHistoryConsistency.orderedFrom start ((visible h xs).map (event c h)))
    (tr : PaymentTrace h.cut h.known a ((visible h xs).map (event c h)) last) :
    ∃ rs, run c h start a.remaining xs = .ok rs := by
  induction xs generalizing a start with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    rw [run]
    cases future : h.cut.before x.stamp with
    | true =>
      simp only [visible,List.filter,future,Bool.not_true] at tr ord
      exact ih start a ord tr
    | false =>
      simp only [visible,List.filter,future,Bool.not_false,List.map_cons] at tr ord
      have past : x.stamp.before start = false := ord.1
      simp only [past,Bool.false_eq_true,if_false]
      cases tr with
      | future later =>
        change h.cut.before x.stamp = true at later
        rw [future] at later
        contradiction
      | @entry _ _ _ next _ _ shares out w balances _ _ tail =>
        let f := input c h a.remaining x
        have fit : valid f := ⟨DatedObservations.le_trans future clock,
          PaymentDirectionConsistency.feasible_of_allows w.1.1⟩
        obtain ⟨p,eq⟩ := exists_payment f fit
        let r := Record.mk f p eq
        let atCut : Assessment PaymentConsistency.History Unit :=
          ⟨(received f).history,h.cut,h.known,()⟩
        have joint := posted_witness atCut ⟨clock,fit.2⟩ p eq
        have same := combined_outcome_unique atCut w.1 joint.1
        cases same
        have a1 : (remaining r).first = next.remaining.first := balances .first
        have a2 : (remaining r).second = next.remaining.second := balances .second
        have b : remaining r = next.remaining := by
          cases g : remaining r
          cases e : next.remaining
          rw [g,e] at a1 a2
          simp_all only [Amounts.mk.injEq]
        obtain ⟨rs,good⟩ := ih x.stamp next ord.2 tail
        rw [← b] at good
        split
        · rename_i err fail
          change post f = .error err at fail
          rw [eq] at fail
          contradiction
        · rename_i v pass
          change post f = .ok v at pass
          cases Except.ok.inj (pass.symm.trans eq)
          refine ⟨r::rs,?_⟩
          change (run c h x.stamp (remaining r) xs).map (r :: ·) = _
          rw [good]
          rfl

end Obligations.Audit.BookPayments
