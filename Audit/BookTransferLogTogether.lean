import Audit.BookTransferLogBank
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

def verified (mode : Reading) (date : Bool) (d : Int) (court : Nat) (q : Journal → Nat → Prop)
    (xs : List Back) (ys : List Refund) (rs : Report) (x : Nat) (c : Causation) (u v : Nat) :=
  joint mode date d court q (merge xs ys) rs x c u v ∧
    ∀ t, through t actual.cut →
      ∃ entries, (account xs).returnsThrough t = .ok entries ∧
        paid entries = (state (merge xs ys) t).reimbursed

theorem exact105 (mode : Reading) (date : Bool) (d : Int) (court : Nat) (qs : Queries)
    (xs : List Back) (ys : List Refund) (rs : Report) (x : Nat) (c : Causation) (u v : Nat) :
    check mode date d court (merge xs ys) rs x c u v qs = true ↔
      verified mode date d court (asks qs) xs ys rs x c u v := by
  rw [check_exact]
  exact ⟨fun h => ⟨h,fun t le => fromAccount xs ys t le h.1⟩,And.left⟩

theorem balance (mode : Reading) (date : Bool) (d : Int) (court : Nat) (q : Journal → Nat → Prop)
    (xs : List Back) (ys : List Refund) (rs : Report) (x : Nat) (c : Causation) (u v : Nat)
    (h : verified mode date d court q xs ys rs x c u v) :
    ∃ entries, (account xs).returnsThrough actual.cut = .ok entries ∧ paid entries = 420 ∧
      ∀ t, through t actual.cut →
        (state (merge xs ys) t).bank ≤ d.toNat ∧
        (state (merge xs ys) t).principal ≤ burden d := by
  obtain ⟨entries,he,eq⟩ := h.2 _ (self _)
  refine ⟨entries,he,eq.trans h.1.2.1,?_⟩
  obtain ⟨_,_,_,_,_,_,_,viable,_⟩ := (joint_iff ..).mp h.1
  intro t _
  rcases every (merge xs ys) t with empty|mem
  · rw [empty]; exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  have law := BookRecoup.no_excess _ _ _ _ viable _ mem
  exact ⟨law.1,law.2.1⟩

end Obligations.Audit.BookTransferLog
