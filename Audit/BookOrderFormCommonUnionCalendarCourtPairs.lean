import Audit.BookOrderFormCommonUnionCalendarCourtConflict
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

def conflicts :=
  (ids.bind fun i => ids.map fun j => (i,j)).filter (clash rows courts parts req early)

theorem conflict_exact (cover : ∀ i, i ∈ ids) (own : original rows sources req early xs) (i j : I) :
    (i,j) ∈ conflicts rows courts parts req early ids ↔
      ¬ Safe (readFile (courts j) (parts j)) early (xs i) := by
  rw [conflicts,List.mem_filter,← pair_exact _ _ _ _ _ _ own]
  have m : (i,j) ∈ ids.bind (fun a => ids.map fun b => (a,b)) :=
    (Composition.member_bind ..).mpr ⟨i,cover i,List.mem_map.mpr ⟨j,cover j,rfl⟩⟩
  simp [m]

theorem no_conflicts (cover : ∀ i, i ∈ ids) (own : original rows sources req early xs) :
    conflicts rows courts parts req early ids = [] ↔ possible rows sources req early xs := by
  rw [criterion _ _ _ _ _ _ cover own]
  constructor
  · intro h i j
    apply Classical.byContradiction
    intro bad
    have m := (conflict_exact _ _ _ _ _ _ _ cover own i j).mpr bad
    rw [h] at m
    contradiction
  intro ok
  cases h : conflicts rows courts parts req early ids with
  | nil => rfl
  | cons p ps =>
    have m : (p.1,p.2) ∈ conflicts rows courts parts req early ids := by rw [h]; exact .head _
    exact False.elim ((conflict_exact _ _ _ _ _ _ _ cover own _ _).mp m (ok _ _))

def disputed (q : Certified P) (others : List (Certified P)) :=
  others.filter fun v => decide (courtId v.entry = courtId q.entry) && !matchesCourt v q

theorem disputed_exact (q v : Certified P) (others : List (Certified P)) :
    v ∈ disputed q others ↔ v ∈ others ∧ courtId v.entry = courtId q.entry ∧ v.entry ≠ q.entry := by
  rw [disputed,List.mem_filter]
  simp [← Bool.not_eq_true,exact_court]

theorem disputed_conflict (cover : ∀ i, i ∈ ids) (own : original rows sources req early xs)
    (i j : I) (q v : Certified P) (read : q.entry = (xs i).packet.q)
    (bad : v ∈ disputed q (courts j)) :
    (i,j) ∈ conflicts rows courts parts req early ids ∧ ¬ possible rows sources req early xs := by
  obtain ⟨m,key,diff⟩ := (disputed_exact ..).mp bad
  have fail : ¬ Safe (readFile (courts j) (parts j)) early (xs i) := by
    intro ok
    rw [read] at key diff
    exact diff (ok.courts v.entry (List.mem_map.mpr ⟨v,m,rfl⟩) key)
  exact ⟨(conflict_exact _ _ _ _ _ _ _ cover own i j).mpr fail,
    fun h => fail ((criterion _ _ _ _ _ _ cover own).mp h i j)⟩

end Court
end Calendar
end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
