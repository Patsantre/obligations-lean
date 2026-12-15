import Audit.BookOrderFormCommonRead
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
variable (ar : Archive P) (req : I → Request P B) (early : Early)
  (xs : I → Loaded P B) (ds : I → Draft ar rows)

def complete := ∀ i, supported rows ar (req i) early (xs i)
def builtAll := ∀ i, Built (xs i).packet rows (timing (xs i).packet early) (xs i).summary (ds i)

def lotKey (i : I) (lot : Lot) := (debtOf (xs i).packet.p,lot.id)

theorem simultaneous (ok : builtAll rows ar early xs ds) :
    certifiedAll ds (lotKey xs) := by
  apply (realization ..).mpr
  refine ⟨fun k => early k.1 k.2,?_⟩
  intro i
  change total ((ds i).data.lots.filter (includeAt (ds i).deal.effective
    (timing (xs i).packet early))) = (ds i).gross
  rw [(ok i).summary,(ok i).transfer,(ok i).cash]
  rfl

theorem together (h : complete rows ar req early xs) :
    ∃ ds : I → Draft ar rows, builtAll rows ar early xs ds ∧ certifiedAll ds (lotKey xs) := by
  have found (i : I) := construct rows ar (req i) early (xs i) (h i)
  let family := fun i => (found i).choose
  have ok : builtAll rows ar early xs family := fun i => (found i).choose_spec
  exact ⟨family,ok,simultaneous rows ar early xs family ok⟩

variable (ids : List I) (cover : ∀ i, i ∈ ids)
def gather : Option (I → Loaded P B) :=
  if h : ids.all (fun i => (fetch rows ar (req i) early).isSome) = true then
    some (fun i => (fetch rows ar (req i) early).get ((List.all_eq_true.mp h) i (cover i)))
  else none

theorem gather_exact : gather rows ar req early ids cover = some xs ↔ complete rows ar req early xs := by
  unfold gather
  split
  · rename_i h
    constructor
    · intro e
      cases e
      intro i
      exact (fetch_exact ..).mp (Option.some_get _).symm
    intro ok
    apply congrArg some
    funext i
    exact Option.some.inj ((Option.some_get _).trans ((fetch_exact ..).mpr (ok i)))
  rename_i h
  refine iff_of_false (by simp) ?_
  intro ok
  apply h
  apply List.all_eq_true.mpr
  intro i _
  exact Option.isSome_iff_exists.mpr ⟨_,(fetch_exact ..).mpr (ok i)⟩

end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
