import Audit.BookReconcileLogAssess
namespace Obligations.Audit.BookReconcileLog
open BookTransferLog
open BookBankGap (actual)
open BookRecoup (Credit)
open Surety (Moment)
open IndependentGuarantee.Variation (byTime)
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
open BookCoercion (Reading)
open BookAuthorArchive (Queries asks)
open BookUnified (burden)
variable (mode : Reading) (date : Bool) (d : Int) (court : Nat) (qs : Queries)
    (xs : List Back) (ys : List Refund) (rs : Report) (x : Nat) (c : Causation) (u v : Nat)

def reconciled :=
  verified mode date d court (asks qs) xs ys rs x c u v ∧
    ∃ out e, restorationRows ys actual.cut = .ok out ∧
      reusedReceipt out xs actual.cut = false ∧
      BookExpenseLink.extra x c = some e ∧
      (∀ t, matchesAt xs ys out t) ∧
      u + restoredBy out .guarantor .capital actual.cut = d.toNat ∧
      v + restoredBy out .principal .capital actual.cut +
        restoredBy out .principal (.expense "кредит") actual.cut = burden d + e ∧
      ∀ t, through t actual.cut → ∃ receipts,
        (account xs).returnsThrough t = .ok receipts ∧
        let b := restoredBy out .guarantor .capital t
        let p := restoredBy out .principal .capital t
        let r := restoredBy out .principal (.expense "кредит") t
        b + paid receipts ≤ 450 ∧ p ≤ paid receipts ∧
        b + p ≤ 50 ∧ r ≤ e ∧ b + p + r + u + v ≤ 50 + e

theorem exact105 :
    check mode date d court (merge xs ys) rs x c u v qs = true ↔
      reconciled mode date d court qs xs ys rs x c u v := by
  rw [BookTransferLog.exact105]
  refine ⟨fun h => ⟨h,?_⟩,And.left⟩
  obtain ⟨out,eq,distinct,all⟩ := allTimes _ _ h.1.1
  obtain ⟨e,he,b,p,_⟩ := conserved _ _ _ _ _ _ _ _ _ _ _ h.1
  obtain ⟨e',he',lim⟩ := funded _ _ _ _ _ _ _ _ _ _ _ _ h
  have same := Option.some.inj (he'.symm.trans he)
  subst e'
  obtain ⟨be,pe,re⟩ := all actual.cut
  refine ⟨out,e,eq,distinct,he,all,by rw [be];exact b,by rw [pe,re];exact p,?_⟩
  intro t le
  obtain ⟨entries,h1,_,_,rest⟩ := lim t le
  obtain ⟨bt,pt,rt⟩ := all t
  refine ⟨entries,h1,?_⟩
  rw [bt,pt,rt]
  exact rest

end Obligations.Audit.BookReconcileLog
