import Audit.BookRevisitCounter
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

def eligible := "т" ∉ new.filterMap Reimbursement.demand ∧
  ∀ r ∈ new, through r.atTime actual.cut

def certified :=
  Legal ls new ps ∧
  aligned ls new "т" (extract "т" ps) mode date d court questions xs ys rs x c u v ∧
  consistentShares d xs ys rs x c ∧ original ls d xs ys rs x c u v

theorem supportAt (ok : certified ls old ps mode date d court questions xs ys rs x c u v) :
    supported ls "т" := by
  have h := ok.2.1.1
  exact ((ChoiceLossBook.mem_append ..).mp ((mem_keys ..).mp h.1)).resolve_right h.2.1

theorem carry (ord : CapitalSweep.Newest ls.reverse)
    (ok : certified ls old ps mode date d court questions xs ys rs x c u v)
    (ad : eligible new) (law : Legal ls new qs) (same : extract "т" ps = extract "т" qs) :
    certified ls new qs mode date d court questions xs ys rs x c u v := by
  have k := supportAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ok
  obtain ⟨_,⟨info,_,joint,w,_,eq,all⟩,rest⟩ := ok
  refine ⟨law,⟨?_,(BookPayers.capital _ _ ord).mpr ⟨qs,law⟩,joint,qs,law,rfl,?_⟩,rest⟩
  · rw [←same]
    exact ⟨present _ _ _ k,ad.1,info.2.2.1,ad.2,info.2.2.2.2⟩
  intro a le
  obtain ⟨receipts,run,_,paid⟩ := all a le
  refine ⟨receipts,run,outside _ _ _ ad.1,?_⟩
  rw [paid,←BookPayers.reading,eq,same,BookPayers.reading]

theorem bank_iff (ord : CapitalSweep.Newest ls.reverse) :
    jointCheck ls new mode date d court questions xs ys rs x c u v = true ↔
    ∃ ps, certified ls new ps mode date d court questions xs ys rs x c u v := by
  rw [BookPayers.certified105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ ord]
  constructor
  · rintro ⟨z,h,rest⟩
    have p : ∃ ps, Legal ls new ps ∧ extract "т" ps = z := by
      obtain ⟨w,l,e,_⟩ := h.2.2.2
      exact ⟨_,l,e⟩
    obtain ⟨w,l,rfl⟩ := p
    exact ⟨w,l,h,rest⟩
  rintro ⟨w,_,h,rest⟩
  exact ⟨_,h,rest⟩

end Obligations.Audit.BookRevisit
