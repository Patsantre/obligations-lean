import Audit.BookRevisitBank
namespace Obligations.Audit.BookRevisit
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister
open BookPayers (Slice extract aligned original consistentShares jointCheck)
open BookTransferLog (Back Refund Report through)
open BookBankGap (actual)
open BookCoercion (Reading)
open BookAuthorArchive (Queries)
open IndependentGuarantee.BeneficiaryLiability (Causation)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable (ls : List (RecoveryLine String)) (old new : List (Row String))
  (lock : String → Bool) (ps qs : List (Posting String))
  (mode : Reading) (date : Bool) (d : Int) (court : Nat) (questions : Queries)
  (xs : List Back) (ys : List Refund) (rs : Report) (x : Nat) (c : Causation) (u v : Nat)

theorem prior105 (ord : CapitalSweep.Newest ls.reverse)
    (ad : eligible old) (h : refines old new)
    (yes : jointCheck ls new mode date d court questions xs ys rs x c u v = true) :
    jointCheck ls old mode date d court questions xs ys rs x c u v = true := by
  rw [bank_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ ord] at yes ⊢
  obtain ⟨w,k⟩ := yes
  exact ⟨w,carry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ord k ad
    (restrict _ _ _ h _ k.1) rfl⟩

theorem revised105 (ord : CapitalSweep.Newest ls.reverse) (ad : eligible new)
    (held : lock "т" = true) (steps : List (List (Row String))) (h : increasing old steps new)
    (ok : certified ls old ps mode date d court questions xs ys rs x c u v)
    (got : follow ls new lock steps ps = some qs) :
    certified ls new qs mode date d court questions xs ys rs x c u v ∧ preserves lock ps qs := by
  have m := final_sound _ _ _ _ _ _ _ h ok.1 got
  exact ⟨carry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ord ok ad m.1 (m.2 "т" held),m.2⟩

theorem path105 (ord : CapitalSweep.Newest ls.reverse) (ad : eligible new)
    (held : lock "т" = true) (steps : List (List (Row String))) (h : increasing old steps new)
    (ok : certified ls old ps mode date d court questions xs ys rs x c u v) :
    (∃ out, follow ls new lock steps ps = some out) ↔
      ∃ out, certified ls new out mode date d court questions xs ys rs x c u v ∧
        preserves lock ps out := by
  constructor
  · rintro ⟨out,got⟩
    exact ⟨_,revised105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ord ad held steps h ok got⟩
  rintro ⟨out,yes,same⟩
  exact (path_iff _ _ _ _ _ _ h ok.1).mpr ⟨out,yes.1,same⟩

end Obligations.Audit.BookRevisit
