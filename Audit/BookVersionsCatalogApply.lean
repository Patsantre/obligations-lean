import Audit.BookVersionsCatalog
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Sales.Timed Paragraphs ParagraphSources BookSuretyPayment
namespace Catalog
variable {D : Type _} (src : D → Source P r) (lock : D → Prop)

local notation "F" => derive src lock

theorem permitted_amount (data : ready src lock) (agree : courtroom src lock) (i) :
    BookSanctions.allowed (src i).court ((F).court (courtFacts (src i))) := by
  by_cases held : frozen src lock i
  · rw [← keep_award src lock agree i held]
    exact (src i).allowed
  have free : (src i).court.terms.record = none :=
    Classical.byContradiction (fun h => held (.inr h))
  by_cases seen : ∃ x, recorded src lock (courtFacts (src i)) x
  · simp only [derive,dif_pos seen]
    obtain ⟨j,e,_,p⟩ := seen.choose_spec
    rw [← p]
    exact transfer_award (data.1 i) (data.1 j) e.symm free
  have old : ∃ t : Source P r, anchored t ∧ courtFacts t = courtFacts (src i) :=
    ⟨_,data.1 i,rfl⟩
  simp only [derive,dif_neg seen,defaultPolicy,dif_pos old]
  exact transfer_award (data.1 i) old.choose_spec.1 old.choose_spec.2.symm free

theorem legal_share (agree : banking src) (i) (t : Source P r) (frame : Preserved (src i) t)
    (n) (hit : t.difference = some n) :
    (share t (byFacts F) : Int) = n + fee t := by
  have known := keep_share src lock agree i n (frame.observed.symm.trans hit)
  have f : fee t = fee (src i) := congrArg (fun b => b.award.grossLiability) frame.bank
  obtain ⟨v,⟨l,u⟩,eq⟩ := individually (fun _ : Unit => t) ()
  have ev : (v : Int) = n + fee t := eq n hit
  rw [← f,← ev,Int.toNat_ofNat] at known
  have key : (byFacts F).bank (bankRef t) = v := by
    rw [bank_frame frame]
    exact known
  change BookBankGap.lo (docs t).bank ≤ v at l
  change v ≤ BookBankGap.hi (docs t).bank at u
  rw [share,key,Nat.max_eq_right l,Nat.min_eq_right u,ev]

def retains (i : D) (t : Source P r) :=
  Preserved (src i) t ∧ (frozen src lock i → t = src i) ∧
    (t.penalty = (src i).penalty → t = src i)

theorem realize (data : ready src lock) (court : courtroom src lock) (bank : banking src) (i) :
    ∃ t, retains src lock i t ∧ reflects t (byFacts F) := by
  let x := (F).court (courtFacts (src i))
  have make : ∃ t, retains src lock i t ∧ t.penalty = x := by
    by_cases h : (src i).penalty = x
    · exact ⟨_,⟨unchanged_frame _,fun _ => rfl,fun _ => rfl⟩,h⟩
    have free := fun b => h (keep_award src lock court i b)
    obtain ⟨t,frame,e⟩ := data.2 i free x (permitted_amount src lock data court i)
    exact ⟨t,⟨frame,fun b => (free b).elim,fun p => (h (p.symm.trans e)).elim⟩,e⟩
  obtain ⟨t,h,e⟩ := make
  refine ⟨t,h,?_,legal_share src lock bank i t h.1⟩
  rw [h.1.ref]
  exact e

end Catalog

end Obligations.Audit.BookFill.Versions
