import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossChain
namespace Obligations.Audit.FiniteConsistency
open BookFill BookFill.Sales BookFill.Sales.Timed BookFill.Sales.Timed.OrderAudit
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open FromForm FromForm.Common FromForm.Common.Union.Calendar
open FromForm.Common.Union.Calendar.Court FromForm.Common.Union.Calendar.Court.Recovered

variable {P B J Q : Type} [DecidableEq P] [DecidableEq B]
open Surety (Moment)
open Subsidiary (Portion)
open PortionPartitionConsistency
namespace History
namespace Posting
open Refunds
namespace IdentityCheck
namespace Succession
namespace Path
namespace Revision
namespace Archive
namespace Gap
namespace Bundle
namespace Missing
namespace Cross


variable (cut seen later : Moment) (f : File P) (n : Nat) (a : Layout P)

theorem resizedAcross (ok : possible cut seen f a) (b : Layout P) :
    possible cut later (resize f n) b ↔
      acceptsFace cut f n = true ∧ (∃ u, possible cut later f u) ∧ b = a := by
  constructor
  · intro h
    have eq : a = b := funext fun i => sameUnit i seen cut later cut f (resize f n) a b ok h rfl
    have fitsOld : fits f.source.face (visible cut f) := by
      obtain ⟨_,ds,m,v⟩ := ok
      exact fun d u => fitsCard _ _ _ _ _ _ v d ((sameMembers _ _ m d).mpr u)
    have restore := (resize_exact later cut (resize f n) f.source.face b h b).mpr ⟨fitsOld,rfl⟩
    have original : possible cut later f b := by simpa [resize] using restore
    exact ⟨(face_exact _ _ _ _ _ original).mpr ((recover ..).mpr h),⟨b,original⟩,eq.symm⟩
  rintro ⟨fitsNew,⟨u,hu⟩,same⟩
  subst b
  have eq : a = u := funext fun i => sameUnit i seen cut later cut f f a u ok hu rfl
  subst u
  exact (recover ..).mp ((face_exact _ _ _ _ _ hu).mp fitsNew)

theorem revisedAcross (reg reg' : Register P) (z w : Snapshot P) (r t : Setoff.Result P)
    (q : Demand P) (file : reg (address q) = some (.sequence f))
    (file' : reg' (address q) = some (.sequence (resize f n)))
    (ok : supports (normalize reg) z r q) :
    supports (normalize reg') w t q ↔
      w.input.seen.before q.span.cut = false ∧ (resize f n).source ∈ obligations w ∧
      q.span.lo + q.span.size ≤ n ∧ acceptsFace q.span.cut f n = true ∧
      (∃ u, possible q.span.cut w.input.seen f u) ∧ live t q = .ok q.span.size ∧
      ∀ d ∈ visible q.span.cut f, openAt t f.source.target d := by
  obtain ⟨_,_,target,size,_,_,⟨b,v,auth⟩,_⟩ := (normalized_exact _ _ _ _ _ file).mp ok
  rw [normalized_exact _ _ _ _ _ file',feasible]
  constructor
  · rintro ⟨time,mem,_,_,bound,l,⟨c,k,_⟩,o⟩
    obtain ⟨u,h,_⟩ := (resizedAcross _ _ _ _ _ _ v c).mp k
    exact ⟨time,mem,bound,u,h,l,o⟩
  rintro ⟨time,mem,bound,k,h,l,o⟩
  exact ⟨time,mem,target,size,bound,l,⟨b,(resizedAcross _ _ _ _ _ _ v b).mpr ⟨k,h,rfl⟩,auth⟩,o⟩

end Cross
end Missing
end Bundle
end Gap
end Archive
end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
