import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionLinks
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
variable (files : J → Dossier P B)
  {R : Type} (watch : Q → Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)
variable (old new : Snapshot P) (reg : Register P) (plan : Plan)

def solution (f : Source files → String) (xs : List Adjustment) :=
  linked files watch eqs js qs es old new reg plan f ∧ explained files watch eqs js old new f xs

theorem ready (f : Source files → String) (xs : List Adjustment)
    (h : explained files watch eqs js old new f xs) :
    ∃ z, prepare old new = .ok z := by
  obtain ⟨r,s,a,b,_,_,_,vs,_,_,⟨u,_,l⟩,⟨v,_,m⟩⟩ := h
  have left := (extended_exact old u (overlapParts r s) (by
    intro w e
    rw [a] at e
    cases e
    exact fun _ k => List.mem_append_of_mem_left _ k)).mpr l
  have right := (extended_exact new v (overlapParts r s) (by
    intro w e
    rw [b] at e
    cases e
    exact fun _ k => List.mem_append_of_mem_right _ k)).mpr m
  obtain ⟨x,hx,_⟩ := (snapshot_exact ..).mpr left
  obtain ⟨y,hy,_⟩ := (snapshot_exact ..).mpr right
  simp [prepare,a,b,hx,hy,bind,Except.bind,pure,Except.pure]

variable [DecidableEq (Source files)]
def search := (prepare old new).map fun z =>
  (z.reportRows,(links files watch eqs js qs es old new reg plan).filter
    (acceptsLink files watch eqs js qs es z))

theorem search105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (f : Source files → String) (xs : List Adjustment) :
    (∃ fs, search files watch eqs js qs es old new reg plan = .ok (xs,fs) ∧ f ∈ fs) ↔
      solution files watch eqs js qs es old new reg plan f xs := by
  constructor
  · rintro ⟨fs,h,k⟩
    cases e : prepare old new with
    | error err => simp [search,e,Except.map] at h
    | ok z =>
      simp [search,e,Except.map] at h
      rw [← h.2] at k
      obtain ⟨m,u⟩ := List.mem_filter.mp k
      exact ⟨(links_exact _ _ _ _ _ _ _ _ _ _ cj f).mp m,
        (prepared_iff _ _ _ _ _ _ _ _ cj cq ce z e f xs).mp ⟨u,h.1⟩⟩
  intro h
  obtain ⟨z,e⟩ := ready files watch eqs js old new f xs h.2
  obtain ⟨w,k⟩ := (prepared_iff _ _ _ _ _ _ _ _ cj cq ce z e f xs).mpr h.2
  rw [search,e,← k]
  exact ⟨_,rfl,List.mem_filter.mpr ⟨(links_exact _ _ _ _ _ _ _ _ _ _ cj f).mpr h.1,w⟩⟩


end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
