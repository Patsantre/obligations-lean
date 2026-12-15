import Audit.BookDirectionLogLater
namespace Obligations.Audit.BookDirectionLog
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister PaymentAllocation
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
variable {K : Type} [DecidableEq K]

open BookTransferLog (Back Refund Report)
open IndependentGuarantee.BeneficiaryLiability (Causation)
variable (ls : List (RecoveryLine String)) (cs : List (Row String))
  (readMode : Reading) (instructions : List (Instruction String)) (ps : List (Posting String))
  (mode : BookCoercion.Reading) (date : Bool) (d : Int) (court : Nat)
  (questions : BookAuthorArchive.Queries)
  (xs : List Back) (ys : List Refund) (rs : Report) (x : Nat) (c : Causation) (u v : Nat)

def bank :=
  match solve ls cs readMode instructions with
  | .error _ => false
  | .ok p =>
    BookPayers.validate ls cs "т" (BookPayers.extract "т" p) mode date d court questions xs ys rs x c u v &&
    BookPayers.compare ls d xs ys rs x c u v

theorem bank_iff (ord : CapitalSweep.Newest ls.reverse) :
    bank ls cs readMode instructions mode date d court questions xs ys rs x c u v = true ↔
      ∃ p, settled ls cs readMode instructions p ∧
        BookRevisit.certified ls cs p mode date d court questions xs ys rs x c u v := by
  unfold bank
  simp only [←solve_iff]
  cases e : solve ls cs readMode instructions with
  | error => simp
  | ok p =>
    have law := ((solve_iff ..).mp e).2.2
    simp only [Bool.and_eq_true,BookPayers.all105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ord,
      BookPayers.comparison,Except.ok.injEq]
    constructor
    · rintro ⟨h,k⟩
      exact ⟨p,rfl,law,h,BookPayers.sharesAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h,k⟩
    rintro ⟨_,rfl,_,h,_,k⟩
    exact ⟨h,k⟩

end Obligations.Audit.BookDirectionLog
