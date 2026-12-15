import Audit.BookOrderFormCommonUnionSufficient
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
variable (db : I → Archive P) (req : I → Request P B) (early : Early)
  (xs : I → Loaded P B) (ids : List I) (cover : ∀ i, i ∈ ids)

def original := ∀ i, supported rows (db i) (req i) early (xs i)
def pairwise := ∀ i j, Safe (db j) early (xs i)
noncomputable def combined := collapse (concatenate db ids)
def possible := ∃ ar : Archive P, (∀ i, Includes (db i) ar) ∧ complete rows ar req early xs

theorem includes_all (cover : ∀ i, i ∈ ids) (i : I) : Includes (db i) (combined db ids) :=
  retained _ _ (included db ids i (cover i))

theorem combine (cover : ∀ i, i ∈ ids) (own : original rows db req early xs)
    (ok : pairwise db early xs) : complete rows (combined db ids) req early xs := by
  intro i
  exact transfer _ _ _ _ _ _ (own i)
    (sufficient _ _ _ _ (included db ids i (cover i)) (own i).2 (safe_all _ _ _ _ (ok i)))

theorem criterion (cover : ∀ i, i ∈ ids) (own : original rows db req early xs) :
    possible rows db req early xs ↔ pairwise db early xs := by
  constructor
  · rintro ⟨ar,inc,h⟩ i j
    exact necessary _ _ _ (h i).2 _ (inc j)
  intro ok
  exact ⟨_,includes_all db ids cover,combine _ _ _ _ _ _ cover own ok⟩

theorem union105 (own : original rows db req early xs) :
    gather rows (combined db ids) req early ids cover = some xs ↔
      possible rows db req early xs ∧
        ∃ ds : I → Draft (combined db ids) rows,
          builtAll rows (combined db ids) early xs ds ∧ certifiedAll ds (lotKey xs) := by
  rw [gather_exact]
  constructor
  · intro h
    exact ⟨⟨_,includes_all db ids cover,h⟩,together _ _ _ _ _ h⟩
  rintro ⟨ok,_⟩
  exact combine _ _ _ _ _ _ cover own ((criterion _ _ _ _ _ _ cover own).mp ok)

theorem two_only (cover : ∀ i, i ∈ ids) (own : original rows db req early xs) :
    possible rows db req early xs ↔
      ∀ i j, ∃ ar, Includes (db i) ar ∧ Includes (db j) ar ∧
        supported rows ar (req i) early (xs i) ∧ supported rows ar (req j) early (xs j) := by
  constructor
  · rintro ⟨ar,inc,h⟩ i j
    exact ⟨ar,inc i,inc j,h i,h j⟩
  intro pairs
  apply (criterion _ _ _ _ _ _ cover own).mpr
  intro i j
  obtain ⟨ar,_,inc,h,_⟩ := pairs i j
  exact necessary _ _ _ h.2 _ inc

end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
