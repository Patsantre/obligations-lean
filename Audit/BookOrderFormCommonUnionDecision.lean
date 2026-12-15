import Audit.BookOrderFormCommonUnionSplice
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace FromForm
variable {B : Type} [DecidableEq B] (z : Intake.Packet P B)
  (rows : List (Notice String)) (o : Order) (s : Summary String P)
open BookSuretyPayment
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
namespace Common
open Timeline Timeline.Slices Timeline.Slices.Vouchers
namespace Union
variable (core : Archive P) (parts : I → Fragment P) (req : I → Request P B)
  (early : Early) (xs : I → Loaded P B) (ids : List I) (cover : ∀ i, i ∈ ids)
local notation "pieces" => fun i => install core (parts i)

def resolve :=
  if ids.all (fun i => (fetch rows (install core (parts i)) (req i) early).isSome)
  then gather rows (splice core parts ids) req early ids cover
  else none

theorem resolve_exact :
    resolve rows core parts req early ids cover = some xs ↔
      original rows pieces req early xs ∧ possible rows pieces req early xs := by
  unfold resolve
  split
  · rename_i h
    rw [gather_exact]
    constructor
    · intro ok
      refine ⟨?_,⟨_,keeps core parts ids cover,ok⟩⟩
      intro i
      obtain ⟨y,e⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp h i (cover i))
      have old := (fetch_exact ..).mp e
      have eq := unchanged rows core req early i (parts i) _ y (xs i) old (ok i)
      exact eq ▸ old
    rintro ⟨own,possible⟩
    exact (splice_exact _ _ _ _ _ _ _ cover own).mpr possible
  rename_i h
  refine iff_of_false (by simp) ?_
  rintro ⟨own,_⟩
  apply h
  apply List.all_eq_true.mpr
  intro i _
  exact Option.isSome_iff_exists.mpr ⟨xs i,(fetch_exact ..).mpr (own i)⟩

theorem pairs105 :
    (resolve rows core parts req early ids cover).isSome = true ↔
      ∃ ys, original rows pieces req early ys ∧
        ∀ i j, ∃ ar, Includes (install core (parts i)) ar ∧ Includes (install core (parts j)) ar ∧
          supported rows ar (req i) early (ys i) ∧ supported rows ar (req j) early (ys j) := by
  simp only [Option.isSome_iff_exists,resolve_exact]
  exact ⟨fun ⟨ys,h,p⟩ => ⟨ys,h,(two_only _ _ _ _ _ _ cover h).mp p⟩,
    fun ⟨ys,h,p⟩ => ⟨ys,h,(two_only _ _ _ _ _ _ cover h).mpr p⟩⟩

end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
