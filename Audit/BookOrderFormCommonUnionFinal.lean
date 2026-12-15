import Audit.BookOrderFormCommonUnionStable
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

variable (positions : I → Position P) (extra : List (Offer P)) (face : DebtId → Nat)
  (docs : List (Voucher P)) (ar other : Archive P)
def validIn (rows : List (Notice String)) (req : I → Request P B) (early : Early)
    (xs : I → Loaded P B) (ids : List I) (positions : I → Position P)
    (extra : List (Offer P)) (face : DebtId → Nat) (docs : List (Voucher P)) (ar : Archive P) :=
  complete rows ar req early xs ∧
  ∃ ds : I → Draft ar rows, builtAll rows ar early xs ds ∧ certifiedAll ds (lotKey xs) ∧
    ∀ f, fits rows ar early xs ds ids positions extra face docs f

theorem valid_exact (cover : ∀ i, i ∈ ids) :
    validIn rows req early xs ids positions extra face docs ar ↔
      complete rows ar req early xs ∧
      Common.evaluate rows ar early xs ids positions extra face docs = some true := by
  constructor
  · rintro ⟨h,ds,built,_,all⟩
    exact ⟨h,(evaluate_exact _ _ _ _ _ _ _ _ _ _ _ cover built).mpr (all (fun _ => none))⟩
  rintro ⟨h,pass⟩
  obtain ⟨ds,built,cert⟩ := together _ _ _ _ _ h
  exact ⟨h,ds,built,cert,fun f => (evaluate_exact _ _ _ _ _ _ _ _ _ _ f cover built).mp pass⟩

variable (db : I → Archive P)
theorem general105 (cover : ∀ i, i ∈ ids) (own : original rows db req early xs) :
    (∃ a, (∀ i, Includes (db i) a) ∧ validIn rows req early xs ids positions extra face docs a) ↔
      pairwise db early xs ∧ Common.evaluate rows (combined db ids) early xs ids positions extra face docs = some true := by
  constructor
  · rintro ⟨a,inc,h⟩
    obtain ⟨ok,pass⟩ := (valid_exact _ _ _ _ _ _ _ _ _ _ cover).mp h
    have checks := (criterion _ _ _ _ _ _ cover own).mp ⟨a,inc,ok⟩
    exact ⟨checks,(stable _ _ _ _ _ _ _ _ _ _ _ (combine _ _ _ _ _ _ cover own checks) ok).trans pass⟩
  rintro ⟨ok,pass⟩
  exact ⟨_,includes_all db ids cover,(valid_exact _ _ _ _ _ _ _ _ _ _ cover).mpr
    ⟨combine _ _ _ _ _ _ cover own ok,pass⟩⟩

def check := (resolve rows core parts req early ids cover).bind fun ys =>
  Common.evaluate rows (splice core parts ids) early ys ids positions extra face docs

theorem check105 :
    check rows core parts req early ids cover positions extra face docs = some true ↔
      ∃ ys, original rows pieces req early ys ∧ ∃ a, (∀ i, Includes (install core (parts i)) a) ∧
        validIn rows req early ys ids positions extra face docs a := by
  rw [check,Option.bind_eq_some]
  constructor
  · rintro ⟨ys,e,pass⟩
    obtain ⟨own,h⟩ := (resolve_exact ..).mp e
    exact ⟨ys,own,_,keeps core parts ids cover,(valid_exact _ _ _ _ _ _ _ _ _ _ cover).mpr
      ⟨(splice_exact _ _ _ _ _ _ _ cover own).mpr h,pass⟩⟩
  rintro ⟨ys,own,a,inc,h⟩
  obtain ⟨ok,pass⟩ := (valid_exact _ _ _ _ _ _ _ _ _ _ cover).mp h
  have merged := (splice_exact _ _ _ _ _ _ _ cover own).mpr ⟨a,inc,ok⟩
  exact ⟨ys,(resolve_exact ..).mpr ⟨own,a,inc,ok⟩,
    (stable _ _ _ _ _ _ _ _ _ _ _ merged ok).trans pass⟩

end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
