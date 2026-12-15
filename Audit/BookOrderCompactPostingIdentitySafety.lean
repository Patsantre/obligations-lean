import Audit.BookOrderCompactPostingIdentityTargets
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
variable (files : J → Dossier P B)
  {R : Type} (watch : Q → Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)

variable (old new : Snapshot P)

local notation "cs" => catalog files old new js
local notation "ts" => subjects old ++ subjects new
local notation "ds" => references files js watch eqs qs es
local notation "indices" => sources files js

variable (f : Source files → String) (xs : List Adjustment)
def actual (p : Pair P) :=
  ∃ z, (z = old ∨ z = new) ∧ ∃ r, resultOf z = .ok r ∧ p ∈ pairs r

theorem includedTarget (h : solution files watch eqs js qs es old new f xs)
    (p : Pair P) (m : actual old new p) (b : Bool) : onSide p b ∈ (ts) := by
  obtain ⟨r,s,a,c,_,_,_,vs,_,_,⟨_,_,u,ru,eu,_⟩,⟨_,_,v,rv,ev,_⟩⟩ := h.2
  obtain ⟨z,e,w,k,j⟩ := m
  rcases e with rfl|rfl
  · rw [ru] at k
    cases k
    exact List.mem_append_of_mem_left _ (recordedTarget _ _ ru eu _ j b)
  rw [rv] at k
  cases k
  exact List.mem_append_of_mem_right _ (recordedTarget _ _ rv ev _ j b)

theorem sameDebt (h : solution files watch eqs js qs es old new f xs)
    (p q : Pair P) (m : actual old new p) (n : actual old new q) (b c : Bool) :
    key p b = key q c ↔ onSide p b = onSide q c :=
  noCollision cs (ts) ds ((exists_index ..).mpr h.1.1) _ _
    (includedTarget _ _ _ _ _ _ _ _ _ _ h _ m b)
    (includedTarget _ _ _ _ _ _ _ _ _ _ h _ n c)

theorem sameSale (h : solution files watch eqs js qs es old new f xs)
    (p : Pair P) (m : actual old new p) (b : Bool) (x : Source files) :
    key p b = billKey files f x ↔ onSide p b = (sale files x (f x)).target :=
  catalogTarget cs (ts) ds ((exists_index ..).mpr h.1.1) _
    (List.mem_append_of_mem_left _ (h.1.2 x)) _
    (includedTarget _ _ _ _ _ _ _ _ _ _ h _ m b)

end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
