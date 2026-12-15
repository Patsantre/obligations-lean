import Audit.BookTransferLogCases
namespace Obligations.Audit.BookTransferLog
open BookBeneficiary
open BookExpenseLink (recourse evidence)
open BookUnified (burden contribution ledger105)
open BookBankGap (actual)
open BookAuthorArchive (Journal Queries asks)
open BookCoercion (Reading)
open IndependentGuarantee.BeneficiaryLiability (Causation)
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000
open Surety (Moment)
open BookRecoup (Credit)
open IndependentGuarantee.Variation (Reimbursement)
open IndependentGuarantee.BeneficiaryLiability (Restoration)

open IndependentGuarantee.Variation hiding Moment

variable (mode : Reading) (date : Bool) (d : Int) (court : Nat) (q : Journal → Nat → Prop)
    (xs : List Back) (ys : List Refund) (rs : Report) (x : Nat) (c : Causation) (u v : Nat)


theorem funded (h : verified mode date d court q xs ys rs x c u v) :
    ∃ e, BookExpenseLink.extra x c = some e ∧
    ∀ t, through t actual.cut → ∃ receipts,
      (account xs).returnsThrough t = .ok receipts ∧
      let z := state (merge xs ys) t
      paid receipts = z.reimbursed ∧ paid receipts ≤ 420 ∧
      z.bank + paid receipts ≤ 450 ∧ z.principal ≤ paid receipts ∧
      z.bank + z.principal ≤ 50 ∧ z.expense ≤ e ∧
      z.bank + z.principal + z.expense + u + v ≤ 50 + e := by
  have sums := conserved _ _ _ _ _ _ _ _ _ _ _ h.1
  obtain ⟨e,cost,_,_,all⟩ := sums
  obtain ⟨m,hm,_,⟨_,f,law,_,_,each⟩,_⟩ := h.1.2.2
  have eq : m = e := Option.some.inj (hm.symm.trans cost)
  subst m
  refine ⟨e,cost,?_⟩
  intro t le
  obtain ⟨receipts,ok,book⟩ := h.2 t le
  refine ⟨receipts,ok,?_⟩
  let z := state (merge xs ys) t
  have bound : BookRecoup.covers f e z := each t le
  have low : f 0 = 0 := law.2.1 _ (.head _)
  have high : f 450 = 50 := law.2.1 _ (.tail _ (.head _))
  have prev := law.1 z.reimbursed 0
  have later := law.1 450 z.reimbursed
  have endAt : BookRecoup.follows z (state (merge xs ys) actual.cut) := increasing _ _ _ le
  change paid receipts = z.reimbursed at book
  unfold BookRecoup.covers at bound
  unfold BookRecoup.follows at endAt
  change paid receipts = z.reimbursed ∧ paid receipts ≤ 420 ∧
    z.bank + paid receipts ≤ 450 ∧ z.principal ≤ paid receipts ∧
    z.bank + z.principal ≤ 50 ∧ z.expense ≤ e ∧ z.bank + z.principal + z.expense + u + v ≤ 50 + e
  omega

end Obligations.Audit.BookTransferLog
