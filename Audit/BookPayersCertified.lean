import Audit.BookPayersAward
namespace Obligations.Audit.BookPayers
open IndependentGuarantee.Variation ReturnCapacity

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
open ReturnRegister
variable (ls : List (RecoveryLine String)) (cs : List (Row String))

open BookTransferLog (Back Refund Report merge check state through stamp)
open BookBankGap (actual)
open BookCoercion (Reading)
open BookAuthorArchive (Queries)
open IndependentGuarantee.BeneficiaryLiability (Causation)
variable (zs : List (Slice String)) (mode : Reading) (date : Bool) (d : Int)
  (court : Nat) (qs : Queries) (xs : List Back) (ys : List Refund) (rs : Report)
  (x : Nat) (c : Causation) (u v : Nat)
open IndependentGuarantee.BeneficiaryLiability
open BookTransferLog (points timeline account)
open BookUnified (ledger105 burden)

def consistentShares :=
  let f := curve d xs ys rs
  BookBeneficiary.consistent 450 50 (points (merge xs ys) rs) f ∧
    f 420 = burden d ∧ ∃ e, BookExpenseLink.extra x c = some e ∧
      ∀ a, through a actual.cut → BookRecoup.covers f e (state (merge xs ys) a)

theorem sharesAt (h : aligned ls cs "т" zs mode date d court qs xs ys rs x c u v) :
    consistentShares d xs ys rs x c := by
  have joint := h.2.2.1.1.1
  have rec := ((BookTransferLog.joint_iff ..).mp joint).2.2
  obtain ⟨e,eq,_,ok,_⟩ := (BookRecoup.exact105 ..).mp rec
  obtain ⟨valid,final,pay,_⟩ := BookRecoup.realize _ _ _ _ ok
  refine ⟨valid,final,e,eq,?_⟩
  intro a _
  rcases BookTransferLog.every (merge xs ys) a with z|m
  · rw [z]
    have zero : curve d xs ys rs 0 = 0 := valid.2.1 _ (.head _)
    simp [BookRecoup.covers,BookRecoup.start,zero]
  exact pay _ m

def jointCheck :=
  decideCase ls cs "т" mode date d court qs xs ys rs x c u v &&
    compare ls d xs ys rs x c u v

theorem certified105 (ord : CapitalSweep.Newest ls.reverse) :
    jointCheck ls cs mode date d court qs xs ys rs x c u v = true ↔
      ∃ slices, aligned ls cs "т" slices mode date d court qs xs ys rs x c u v ∧
        consistentShares d xs ys rs x c ∧ original ls d xs ys rs x c u v := by
  rw [jointCheck,Bool.and_eq_true,search105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ord,comparison]
  constructor
  · rintro ⟨⟨z,h⟩,o⟩
    exact ⟨z,h,sharesAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h,o⟩
  rintro ⟨z,h,_,o⟩
  exact ⟨⟨z,h⟩,o⟩

end Obligations.Audit.BookPayers
