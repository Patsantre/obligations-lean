import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossAllUnits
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


namespace RecordBook
variable {I : Type} (ed : I → Edition P) (ids : List I)

def represents (e : Edition P) := ∀ q ∈ e.claims, ∀ i, within q i →
  ∃ c, includes e (point q i) c ∧
    ∃ a, value e (point q i) c = .ok a ∧ (a i).current = q.roles

theorem extract (kind : DebtId → ClaimTransfer.Character) (docs : List (Deed P))
    (z : Snapshot P) (qs : List (Demand P)) (reg : Register P)
    (link : ∀ c ∈ obligations z, reg (code c.target) = some (.sequence (groupFor kind docs c)))
    (v : validBook (normalize reg) z qs) : represents ⟨z,qs,docs,kind⟩ := by
  obtain ⟨_,_,claims⟩ := v
  intro q m i w
  have ok := claims q m
  obtain ⟨_,frame,_,_,u,e,_⟩ := ok.1
  have file := link _ u
  rw [e] at file
  obtain ⟨le,_,_,_,size,_,⟨a,p,k⟩,_⟩ := (normalized_exact reg z _ q _ file).mp ok
  exact ⟨_,⟨⟨u,congrArg code e⟩,Nat.lt_of_lt_of_le w.2 size,le⟩,a,
    ((admissible ..).mp p).1,Option.some.inj (k _ w)⟩

theorem projection (all : ∀ i, i ∈ ids) (paths : linked ed)
    (ok : ∀ j, represents (ed j)) (x : Coordinate) (z : Roles P)
    (h : stated ed x z) :
    ∃ s, lookupAt ed ids x = some s ∧ s.current = z := by
  obtain ⟨j,q,m,w,e,rfl⟩ := h
  obtain ⟨c,u,a,v,t⟩ := ok j q m x.unit w
  rw [e] at u v
  exact ⟨_,(lookup_exact _ _ _ all paths _).mpr ⟨j,c,u,a,v,rfl⟩,t⟩

variable (files : J → Dossier P B)
  {R : Type} (watch : Q → FiniteConsistency.Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)

variable (c : Packet P) (f : Source files → String)

theorem represents105 (ok : c.admitted files watch eqs js qs es f) :
    ∀ b, represents (c.edition b) := by
  obtain ⟨_,_,_,_,reg,plan,h,t⟩ := ok
  have w := ((reconstruct _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp t).2.2
  obtain ⟨_,_,⟨_,u⟩,⟨_,v⟩,⟨d,_⟩,_⟩ := w
  intro b
  cases b
  · exact extract _ _ _ _ _ (oldFile _ _ _ _ _ h) u
  exact extract _ _ _ _ _ (newFile _ _ _ _ _ h d) v

theorem linked105 (ok : c.admitted files watch eqs js qs es f) : linked c.edition := by
  obtain ⟨_,h⟩ := ok
  exact fun _ i j _ _ _ _ => .checked h i j

theorem scope105 (ok : c.admitted files watch eqs js qs es f) (x : Coordinate) :
    (∃ s, lookupAt c.edition [false,true] x = some s) ↔
      ∃ b d, includes (c.edition b) x d := by
  apply coveredAt _ _ _ (by intro i; cases i <;> simp) (linked105 _ _ _ _ _ _ _ _ ok)
  obtain ⟨_,_,l,r,_⟩ := ok
  intro b
  cases b
  · exact l
  exact r

end RecordBook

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
