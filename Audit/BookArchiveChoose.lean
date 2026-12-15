import Audit.BookArchiveLocks
namespace Obligations.Audit.BookFill.ArchiveIntake
open Consistency Composition BookReadings BookChronology Identity Events Origin
open Sales.Timed.OrderAudit.FromForm
open Sales.Timed.OrderAudit.FromForm.Common
open Intake Intake.OriginTrace
variable {P B I : Type} [DecidableEq P] [DecidableEq B] {r : Profile}
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

variable (a : Archive P) (reqs : I → Request P B) (profile : Profile)
variable (locked : I → Bool) (ids : List I)
local notation "choice" => select a reqs profile locked ids

private theorem member {X Y : Type} (f : X → Option Y) (xs : List X) (v : Y) :
    v ∈ xs.filterMap f ↔ ∃ j ∈ xs, f j = some v := by
  induction xs with
  | nil => simp [List.filterMap]
  | cons i xs ih =>
    cases e : f i <;> simp [List.filterMap,e,ih,or_and_right,exists_or,eq_comm]

theorem selected (cover : ∀ i, i ∈ ids) (f : Policy P) (h : preserves a reqs profile locked f) :
    validate a reqs profile locked ids = true := by
  obtain ⟨ok,same⟩ := h
  apply (computed _ _ _ _ _ cover choice).mpr
  refine ⟨ok,?_⟩
  intro i x
  let d := fun j => recover a (reqs j) profile (ok j)
  let src := originals a reqs profile ok
  let k := courtKey (src i)
  let rows := ids.filterMap (atKey a reqs profile locked k)
  have read (j) : atKey a reqs profile locked k j =
      if locked j then (if courtKey (src j) = k then some (src j).penalty else none) else none := by
    have e := (input_exact a (reqs j) profile (d j).file.packet).mpr ⟨d j,rfl⟩
    change _ = if locked j then (if courtId (d j).file.start.court = k then
      some (d j).file.start.penalty else none) else none
    rw [atKey,e,(d j).file.matched.court,(d j).file.matched.choice]
    rfl
  have hit : (src i).penalty ∈ rows := (member ..).mpr ⟨i,cover i,by
    rw [read i,if_pos x,if_pos (show courtKey (src i) = k from rfl)]⟩
  have unique (v) (m : v ∈ rows) : v = (src i).penalty := by
    obtain ⟨j,_,e⟩ := (member ..).mp m
    rw [read j] at e
    split at e
    · rename_i y
      split at e
      · rename_i key
        cases e
        exact normalized _ _ _ _ ok f same j i y x key
      contradiction
    contradiction
  change rows.head?.join = (src i).penalty
  generalize rows = rs at hit unique ⊢
  cases rs with
  | nil => cases hit
  | cons v xs => exact unique v (.head _)

theorem lock105 (cover : ∀ i, i ∈ ids) :
    validate a reqs profile locked ids = true ↔ ∃ f, preserves a reqs profile locked f := by
  constructor
  · intro test
    obtain ⟨ok,h⟩ := (computed _ _ _ _ _ cover choice).mp test
    exact ⟨choice,ok,fun i e => keep _ _ _ ok choice i (h i e)⟩
  rintro ⟨f,h⟩
  exact selected _ _ _ _ _ cover f h

end Obligations.Audit.BookFill.ArchiveIntake
