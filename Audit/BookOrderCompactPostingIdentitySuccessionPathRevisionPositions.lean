import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionJoint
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
variable (prior revised : List (Demand P))
local notation "leftReg" => normalize reg
local notation "rightReg" => normalize (update reg plan)
local notation "left" => includeAreas leftReg old prior
local notation "right" => includeAreas rightReg new revised

theorem positions (f : Source files → String) (xs : List Adjustment)
    (ok : coherent files watch eqs js qs es old new reg plan prior revised f xs)
    (q p : Demand P) (u : q ∈ prior) (v : p ∈ revised)
    (same : address q = address p) (cut : q.span.cut = p.span.cut)
    (seen : old.input.seen = new.input.seen)
    (n : Nat) (m : (address q,n) ∈ plan)
    (i : Nat) (l : within q i) (r : within p i) :
    q.roles = p.roles ∧ q.span.target = p.span.target ∧
      ∃ source, reg (address q) = some (.sequence source) ∧ acceptsFace q.span.cut source n = true := by
  obtain ⟨x,y,⟨_,_,_,a⟩,⟨_,_,_,b⟩,⟨h,_⟩,_⟩ := ok
  have dec : declared old new reg plan := h
  have chosen := listed _ _ _ _ dec _ _ m
  obtain ⟨source,k,_⟩ := dec.1 _ m
  change reg (address q) = some (.sequence source) at k
  have w : update reg plan (address p) = some (.sequence (resize source n)) := by
    rw [← same,update,k,chosen]
  obtain ⟨_,_,eq,_,_,_,⟨A,H,C⟩,_⟩ := (normalized_exact _ _ _ _ _ k).mp (a q u)
  obtain ⟨_,_,ep,_,_,_,⟨B,K,D⟩,_⟩ := (normalized_exact _ _ _ _ _ w).mp (b p v)
  change possible q.span.cut old.input.seen source A at H
  change possible p.span.cut new.input.seen (resize source n) B at K
  rw [← cut,← seen] at K
  have e := ((resize_exact _ _ _ _ _ H B).mp K).2
  subst B
  have c : (A i).current = q.roles := Option.some.inj (C i l)
  have d : (A i).current = p.roles := Option.some.inj (D i r)
  exact ⟨c.symm.trans d,eq.symm.trans ep,source,k,
    (face_exact _ _ _ _ _ H).mpr ((recover ..).mpr K)⟩

theorem cards (f : Source files → String) (xs : List Adjustment)
    (ok : coherent files watch eqs js qs es old new reg plan prior revised f xs)
    (x y : Card P) (u : x ∈ obligations old) (v : y ∈ obligations new)
    (e : code x.target = code y.target) :
    x.target = y.target ∧ y.face = (amountFor plan (code x.target)).getD x.face := by
  obtain ⟨_,_,_,_,l,_⟩ := ok
  exact catalogPair _ _ _ _ _ _ _ _ _ _ _ l x y u v e

end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
