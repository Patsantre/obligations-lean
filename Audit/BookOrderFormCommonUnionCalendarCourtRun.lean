import Audit.BookOrderFormCommonUnionCalendarCourtFile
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
namespace Calendar
namespace Court
open Damages.DefaultInterest CurrencyClause
variable (courts : I → List (Certified P)) (parts : I → File P)
  (req : I → Request P B) (early : Early) (xs : I → Loaded P B)
  (ids : List I) (cover : ∀ i, i ∈ ids)
local notation "sources" => fun i => readFile (courts i) (parts i)
variable (positions : I → Position P) (extra : List (Offer P)) (face : DebtId → Nat)
  (docs : List (Voucher P))

def resolve :=
  if ids.all (fun i => (fetch rows (readFile (courts i) (parts i)) (req i) early).isSome)
  then gather rows (consolidate courts parts ids) req early ids cover
  else none

theorem resolve_exact :
    resolve rows courts parts req early ids cover = some xs ↔
      original rows sources req early xs ∧ possible rows sources req early xs := by
  unfold resolve
  split
  · rename_i h
    rw [gather_exact]
    constructor
    · intro ok
      refine ⟨?_,⟨_,keep courts parts ids cover,ok⟩⟩
      intro i
      obtain ⟨y,e⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp h i (cover i))
      have old := (fetch_exact ..).mp e
      have eq := unchangedIn rows early _ _ (keep courts parts ids cover i) _ y (xs i) old (ok i)
      exact eq ▸ old
    rintro ⟨own,h⟩
    exact (assemble_exact _ _ _ _ _ _ _ cover own).mpr h
  rename_i h
  refine iff_of_false (by simp) ?_
  rintro ⟨own,_⟩
  apply h
  apply List.all_eq_true.mpr
  intro i _
  exact Option.isSome_iff_exists.mpr ⟨xs i,(fetch_exact ..).mpr (own i)⟩

def check := (resolve rows courts parts req early ids cover).bind fun ys =>
  Common.evaluate rows (consolidate courts parts ids) early ys ids positions extra face docs

theorem check105 :
    check rows courts parts req early ids cover positions extra face docs = some true ↔
      ∃ ys, original rows sources req early ys ∧ ∃ a, (∀ i, Includes (readFile (courts i) (parts i)) a) ∧
        validIn rows req early ys ids positions extra face docs a := by
  rw [check,Option.bind_eq_some]
  constructor
  · rintro ⟨ys,e,pass⟩
    obtain ⟨own,h⟩ := (resolve_exact ..).mp e
    exact ⟨ys,own,_,keep courts parts ids cover,(valid_exact _ _ _ _ _ _ _ _ _ _ cover).mpr
      ⟨(assemble_exact _ _ _ _ _ _ _ cover own).mpr h,pass⟩⟩
  rintro ⟨ys,own,a,inc,h⟩
  obtain ⟨ok,pass⟩ := (valid_exact _ _ _ _ _ _ _ _ _ _ cover).mp h
  have merged := (assemble_exact _ _ _ _ _ _ _ cover own).mpr ⟨a,inc,ok⟩
  exact ⟨ys,(resolve_exact ..).mpr ⟨own,a,inc,ok⟩,
    (stable _ _ _ _ _ _ _ _ _ _ _ merged ok).trans pass⟩


end Court
end Calendar
end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
