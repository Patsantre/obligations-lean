import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleUniform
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

variable (z : Snapshot P) (kind : DebtId → ClaimTransfer.Character) (ds : List (Deed P))
theorem observedPiece (h : histories kind ds z) (d : Deed P) (o : observed z d)
    (x : Portion) (m : place x d ∈ ds) :
    ∃ s, proven z.input.seen (kind (key d)) (place x d) s := by
  obtain ⟨_,_,u⟩ := h
  obtain ⟨t,c,v,e⟩ := o
  obtain ⟨⟨a,_,ys,k,b⟩,_⟩ := u c v
  have p : place x d ∈ visible z.input.seen (groupFor kind ds c) :=
    List.mem_filter.mpr ⟨(grouped ..).mpr ⟨m,(placed ..).2.2.trans e.symm⟩,
      by simp [(placed x d).2.1,t]⟩
  rw [← e]
  exact supportedStep _ _ _ _ _ _ b _ ((sameMembers _ _ k _).mpr p)

def whole (d : Deed P) (xs : List Portion) :=
  ∃ s : Step P, s.key = key d ∧ s.effective = date d ∧
    ∀ x ∈ xs, proven z.input.seen (kind (key d)) (place x d) {s with part := x}

theorem allTogether (h : histories kind ds z) (d : Deed P) (o : observed z d)
    (xs : List Portion) (nonempty : 0 < xs.length) (ok : canonicalSet xs)
    (m : ∀ x ∈ xs, place x d ∈ ds) : whole z kind d xs := by
  cases xs with
  | nil => contradiction
  | cons x tail =>
    have u : x ∈ x :: tail := .head _
    obtain ⟨s,p⟩ := observedPiece _ _ _ h d o x (m _ u)
    refine ⟨s,(key_exact _ _ _ _ p).trans (placed ..).2.2,
      (recorded _ _ _ _ p).1.trans (placed ..).2.1,?_⟩
    intro y v
    obtain ⟨t,q⟩ := observedPiece _ _ _ h d o y (m _ v)
    rw [← uniform _ _ _ _ ok x y u v s t p q]
    exact q

theorem memberRow (rows : List (Row P)) (batch : Batch P) (h : reads z rows batch)
    (row : Row P) (m : row ∈ rows) :
    ∃ chunk, explainsRow z row chunk ∧ ∀ d ∈ chunk, d ∈ batch.join := by
  induction rows generalizing batch with
  | nil => contradiction
  | cons y ys ih =>
    cases batch with
    | nil => cases h
    | cons x xs =>
      rw [reads] at h
      rcases List.mem_cons.mp m with rfl|u
      · exact ⟨x,h.1,fun _ k => List.mem_append_of_mem_left _ k⟩
      obtain ⟨chunk,a,b⟩ := ih xs h.2 u
      exact ⟨chunk,a,fun d k => List.mem_append_of_mem_right _ (b d k)⟩

variable (files : J → Dossier P B)
  {R : Type} (watch : Q → FiniteConsistency.Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)
variable (old new : Snapshot P) (kind : DebtId → ClaimTransfer.Character) (rows : List (Row P))
variable (prior revised : List (Demand P))
local notation "auditOne" => evaluate files watch eqs js qs es old new kind
local notation "legal" => Archive.complete files watch eqs js qs es old new kind

theorem whole105 (batch : Batch P) (f : Source files → String) (report : List Adjustment)
    (u : solution files watch eqs js qs es old new kind rows prior revised batch f report)
    (d : Deed P) (e : Evidence) (m : Row.scattered d e ∈ rows) :
    ∃ xs, canonicalSet xs ∧ consistent e xs ∧
      (observed old d → whole old kind d xs) ∧ (observed new d → whole new kind d xs) ∧
      (new.input.seen.before (date d) = false → whole old kind d xs ∨ whole new kind d xs) := by
  obtain ⟨chunk,p,w⟩ := memberRow _ _ _ u.1 _ m
  obtain ⟨xs,k,c,_,rfl⟩ := p
  have mem : ∀ x ∈ xs, place x d ∈ batch.join :=
    fun x v => w _ (List.mem_map_of_mem (fun y => place y d) v)
  have a := fun o => allTogether _ _ _ u.2.2.1 d o xs c.1.1 k mem
  have b := fun o => allTogether _ _ _ u.2.2.2.1 d o xs c.1.1 k mem
  refine ⟨xs,k,c,a,b,?_⟩
  intro t
  cases xs with
  | nil => exact False.elim (Nat.lt_irrefl _ c.1.1)
  | cons x tail =>
    have v := u.2.1 _ (mem x (.head _))
    simp only [observed,(placed x d).2.1,(placed x d).2.2] at v
    exact (v t).elim (fun h => .inl (a h)) (fun h => .inr (b h))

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
