import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossStrictBound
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

namespace Packet
variable (c : Packet P)
variable (files : J → Dossier P B)
  {R : Type} (watch : Q → FiniteConsistency.Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)

variable (f : Source files → String)

theorem paymentRows (ok : c.admitted files watch eqs js qs es f) (b : Bool) (u : State) :
    confirmed u (c.rows b) ↔ traced (c.frame b) u c.areas := by
  obtain ⟨_,r,s,hr,hs,_,_,_,docs,_,_,left,right⟩ := c.prepared _ _ _ _ _ _ _ ok
  have ar : c.areas = overlapParts r s := by simp [areas,hr,hs]
  have sub : ∀ t, resultOf (c.frame b) = .ok t → ∀ p ∈ pairs t, p ∈ c.areas := by
    rw [ar]
    intro t e
    cases b
    · cases Except.ok.inj (hr.symm.trans e)
      exact fun _ h => List.mem_append_of_mem_left _ h
    cases Except.ok.inj (hs.symm.trans e)
    exact fun _ h => List.mem_append_of_mem_right _ h
  have first : inHistory files f watch js (c.frame b) docs c.areas := by
    rw [ar]
    cases b
    · exact left
    exact right
  obtain ⟨a,_,t⟩ := first
  obtain ⟨ss,e,_⟩ := (snapshot_exact _ _).mpr ((extended_exact _ _ _ sub).mpr t)
  rw [← extended_exact _ _ _ sub,← snapshot_exact]
  simp [rows,e]
end Packet

namespace Family
variable (files : J → Dossier P B)
  {R : Type} (watch : Q → FiniteConsistency.Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)

variable {I : Type} (cs : I → Packet P) (ids : List I) (start : I)
variable [DecidableEq (Source files)]

variable {K : Type} [DecidableEq K] (key : I × Bool → K)
def pooled (k : I × Bool) :=
  (sides ids).bind fun l => if key l = key k then stamps cs l else []

theorem pooled_exact (all : ∀ i, i ∈ ids) (k : I × Bool) (a : State) :
    confirmed a (pooled cs ids key k) ↔
    ∀ l, key l = key k → confirmed a (stamps cs l) := by
  constructor
  · intro h l e s m
    exact h s ((Consistency.Composition.member_bind ..).mpr
      ⟨l,sides_all ids all l,by simpa only [if_pos e] using m⟩)
  intro h s m
  obtain ⟨l,_,u⟩ := (Consistency.Composition.member_bind ..).mp m
  split at u
  · exact h l (by assumption) s u
  cases u

def paidTogether (f : Source files → String) :=
  ∃ vs : J → List (Voucher P), (∀ j, realizations (files j) (vs j)) ∧
    (∀ i, check (eqs i) (fun j => answer (vs j)) = true) ∧
    ∃ a : K → State, ∀ i b,
      pinned (returns files f js) watch (Refunds.point files f) vs (a (key (i,b))) ∧
      traced ((cs i).frame b) (a (key (i,b))) (cs i).areas


def reconcile :=
  (sharedArchive files watch eqs js qs es cs ids start).filter fun f =>
    Posting.batch files f watch eqs js qs es (pooled cs ids key) (sides ids)

open RecordBook

theorem reconcile105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (all : ∀ i, i ∈ ids) (f : Source files → String) :
    f ∈ reconcile files watch eqs js qs es cs ids start key ↔
      (∀ i, (cs i).admitted files watch eqs js qs es f) ∧
      (∃ table, exactRecord (books cs) table) ∧ paidTogether files watch eqs js cs key f := by
  rw [reconcile,List.mem_filter,strict105 _ _ _ _ _ _ _ _ start cj cq ce all,
    Posting.batch105 _ _ _ _ _ _ _ _ _ cj cq ce (sides_all ids all) (start,false)]
  constructor
  · rintro ⟨⟨⟨ok,_⟩,tab⟩,_,vs,v,e,h⟩
    have group (t : K) : ∃ a : State, ∀ l, key l = t →
        pinned (returns files f js) watch (Refunds.point files f) vs a ∧
        traced ((cs l.1).frame l.2) a (cs l.1).areas := by
      by_cases used : ∃ k, key k = t
      · obtain ⟨k,rfl⟩ := used
        obtain ⟨a,p,g⟩ := h k
        refine ⟨a,?_⟩
        rintro ⟨i,b⟩ w
        exact ⟨p,((cs i).paymentRows _ _ _ _ _ _ _ (ok i) b _).mp
          ((pooled_exact cs ids key all k a).mp g (i,b) w)⟩
      exact ⟨fun _ _ _ => False,fun l u => False.elim (used ⟨l,u⟩)⟩
    exact ⟨ok,tab,vs,v,e,fun t => Classical.choose (group t),fun i b =>
      Classical.choose_spec (group (key (i,b))) (i,b) rfl⟩
  rintro ⟨ok,⟨tab,u⟩,vs,v,e,a,g⟩
  obtain ⟨_,_,_,_,_,_,_,good,_⟩ := (cs start).prepared _ _ _ _ _ _ _ (ok start)
  have hist : ∀ i b, inHistory files f watch js ((cs i).frame b) vs (cs i).areas :=
    fun i b => ⟨_,g i b⟩
  refine ⟨⟨⟨ok,?_,vs,v,e,hist⟩,tab,u⟩,good,vs,v,e,?_⟩
  · have project (x : Coordinate) (z : Roles P) (h : stated (books cs) x z) :
        ∃ s, tab x = some s ∧ s.current = z := by
      obtain ⟨⟨j,b⟩,q,m,w,d,rfl⟩ := h
      obtain ⟨c,l,a,r,t⟩ := represents105 _ _ _ _ _ _ _ _ (ok j) b q m x.unit w
      rw [d] at l r
      exact ⟨_,(u x _).mpr ⟨(j,b),c,l,a,r,rfl⟩,t⟩
    have unique (x y z) (m : stated (books cs) x y) (n : stated (books cs) x z) : y = z := by
      obtain ⟨s,h,rfl⟩ := project x y m
      obtain ⟨t,k,rfl⟩ := project x z n
      rw [Option.some.inj (h.symm.trans k)]
    obtain ⟨ledger,p,_⟩ := fromSingle _ unique
    exact ⟨ledger,p⟩
  intro k
  refine ⟨a (key k),(g k.1 k.2).1,(pooled_exact cs ids key all k _).mpr ?_⟩
  rintro ⟨i,b⟩ h
  rw [← h]
  exact ((cs i).paymentRows _ _ _ _ _ _ _ (ok i) b _).mpr (g i b).2

theorem refineGroups {T : Type} [DecidableEq T] (f : Source files → String)
    (fine : I × Bool → T) (forget : T → K) (refines : ∀ l, forget (fine l) = key l)
    (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (all : ∀ i, i ∈ ids)
    (ok : f ∈ reconcile files watch eqs js qs es cs ids start key) :
    f ∈ reconcile files watch eqs js qs es cs ids start fine := by
  obtain ⟨v,u,vs,p,q,a,h⟩ :=
    (reconcile105 _ _ _ _ _ _ _ _ start key cj cq ce all f).mp ok
  refine (reconcile105 _ _ _ _ _ _ _ _ start fine cj cq ce all f).mpr
    ⟨v,u,vs,p,q,fun t => a (forget t),?_⟩
  intro i b
  simp only [refines]
  exact h i b

theorem separate [DecidableEq I] (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs)
    (ce : ∀ i, i ∈ es) (all : ∀ i, i ∈ ids) (f : Source files → String) :
    f ∈ reconcile files watch eqs js qs es cs ids start id ↔
      f ∈ sharedArchive files watch eqs js qs es cs ids start := by
  constructor
  · exact fun h => (List.mem_filter.mp h).1
  intro h
  obtain ⟨⟨ok,_,vs,p,q,g⟩,tab⟩ :=
    (strict105 _ _ _ _ _ _ _ _ start cj cq ce all f).mp h
  exact (reconcile105 _ _ _ _ _ _ _ _ start id cj cq ce all f).mpr
    ⟨ok,tab,vs,p,q,fun l => Classical.choose (g l.1 l.2),
      fun i b => Classical.choose_spec (g i b)⟩

end Family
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
