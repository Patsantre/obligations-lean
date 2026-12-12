import Audit.OpenPartsConsistency
import Obligations.Setoff

namespace Obligations.Audit.SetoffChunkConsistency
open Delay Setoff
open Subsidiary (Portion)
open Surety (Moment)

/-- Один проход по открытым остаткам добавляет максимум одно сопоставление
для данной единицы на каждой стороне заявления. -/
theorem one_match_per_unit {S E : Type} [DecidableEq K] [DecidableEq P]
    (a p : Case K P) (active passive : Portion) (cut seen : Moment)
    (xs ys : List Portion) (ax : a.openParts active cut seen = .ok xs)
    (py : p.openParts passive cut seen = .ok ys) (entries : S → List Setoff.Match)
    (write : (s : S) → (c : Chunk) → Except E {t : S // c.Records (entries s) (entries t)})
    (missing : E) (fuel left : Nat) (s last : S)
    (run : packJournal entries write missing fuel left xs ys s = .ok last) (side : Bool) (u : Nat) :
    Setoff.Match.unitCount (entries last) side u ≤ Setoff.Match.unitCount (entries s) side u + 1 := by
  have bound := (packJournal_bounds entries write missing fuel left xs ys s last run side u).2
  have hx := (OpenPartsConsistency.open_parts_exact a active cut seen _ _ xs ax u).1
  have hy := (OpenPartsConsistency.open_parts_exact p passive cut seen _ _ ys py u).1
  cases side <;> simp at bound <;> omega

/-- Когда история предыдущих операций даёт нулевой остаток участка,
следующая проводка сохраняет число упоминаний каждой его единицы в журнале. -/
theorem closed_unit_count_preserved {S E : Type} [DecidableEq K] [DecidableEq P]
    (history : Case K P) (scope piece : Portion) (cut seen : Moment) (xs ys : List Portion)
    (side : Bool) (u : Nat) (v : Position)
    (read : history.openParts scope cut seen = .ok (if side then xs else ys))
    (member : piece ∈ OpenPartsConsistency.subdivision history scope cut .atEvent) (inside : piece.has u = true)
    (balance : history.position piece cut seen = .ok v) (closed : v.outstanding = 0)
    (entries : S → List Setoff.Match)
    (write : (s : S) → (c : Chunk) → Except E {t : S // c.Records (entries s) (entries t)})
    (missing : E) (fuel left : Nat) (s last : S)
    (run : packJournal entries write missing fuel left xs ys s = .ok last) :
    Setoff.Match.unitCount (entries last) side u = Setoff.Match.unitCount (entries s) side u := by
  have excluded := OpenPartsConsistency.closed_piece_excluded history scope piece cut seen
    .atEvent false _ v u read member inside balance closed
  obtain ⟨lower,upper⟩ := packJournal_bounds entries write missing fuel left xs ys s last run side u
  omega

/-- Любая ранее подтверждённая проводка по тому же требованию исключает
повторное погашение своих единиц в следующем проходе зачёта. -/
theorem recorded_unit_count_preserved {S E : Type} [DecidableEq K] [DecidableEq P]
    (book : Discharge.Book K P) (row : Discharge.Record K P) (d : Discharge.Duty K P)
    (history : Case K P) (scope earlier : Portion) (cut seen : Moment) (xs ys : List Portion)
    (side : Bool) (u : Nat) (member : row ∈ book.records) (reached : cut.before row.when = false)
    (found : book.findDuty row.target = .ok d) (read : book.history row.target cut seen = .ok history)
    (range : d.range row.extent = .ok earlier) (inside : earlier.has u = true)
    (established : together [row.ground.applies row.target seen,row.happened.atTime seen] = some true)
    (opened : history.openParts scope cut seen = .ok (if side then xs else ys))
    (entries : S → List Setoff.Match)
    (write : (s : S) → (c : Chunk) → Except E {t : S // c.Records (entries s) (entries t)})
    (missing : E) (fuel left : Nat) (s last : S)
    (run : packJournal entries write missing fuel left xs ys s = .ok last) :
    Setoff.Match.unitCount (entries last) side u = Setoff.Match.unitCount (entries s) side u := by
  obtain ⟨part,valid,applied⟩ := book.history_records_confirmed _ d cut seen history found read row member rfl reached
  cases Except.ok.inj (valid.symm.trans range)
  obtain ⟨e,mem,identity,_,date,extent,_,yes⟩ := applied established
  have frame := (book.history_preserves_facts _ d cut seen history found read).2
  have same := congrArg (fun c : Case K P => c.schedule.ref) frame
  have confirmed : history.confirmedAt cut seen .atEvent e :=
    ⟨identity.trans same.symm,by simp [Side.reached,date,reached],yes⟩
  have excluded := OpenPartsConsistency.confirmed_unit_excluded history scope cut seen .atEvent false
    _ u opened e mem confirmed (by simpa only [extent] using inside)
  obtain ⟨lower,upper⟩ := packJournal_bounds entries write missing fuel left xs ys s last run side u
  omega

/-- Когда объём зачёта равен всему доступному остатку одной стороны,
каждая открытая единица этой стороны отражается в новом сопоставлении ровно один раз. -/
theorem exhausted_side_fully_recorded {S E : Type} [DecidableEq K] [DecidableEq P]
    (history : Case K P) (scope : Portion) (cut seen : Moment) (xs ys : List Portion)
    (side : Bool) (u left : Nat)
    (opened : history.openParts scope cut seen = .ok (if side then xs else ys))
    (full : left = portionUnits (if side then xs else ys))
    (active : left ≤ portionUnits xs) (passive : left ≤ portionUnits ys)
    (entries : S → List Setoff.Match)
    (write : (s : S) → (c : Chunk) → Except E {t : S // c.Records (entries s) (entries t)})
    (missing : E) (s last : S)
    (run : packJournal entries write missing (xs.length+ys.length) left xs ys s = .ok last) :
    Setoff.Match.unitCount (entries last) side u = Setoff.Match.unitCount (entries s) side u +
      (if (if side then xs else ys).any (·.has u) then 1 else 0) := by
  have hits := packJournal_prefix entries write missing left xs ys s last active passive run side u
  rw [prefix_all _ _ _ (by omega)] at hits
  have cap := (OpenPartsConsistency.open_parts_exact history scope cut seen .atEvent false _ opened u).1
  let parts := if side then xs else ys
  change _ = _ + (parts.filter (·.has u)).length at hits
  change (parts.filter (·.has u)).length ≤ 1 at cap
  change _ = _ + (if parts.any (·.has u) then 1 else 0)
  rw [hits]
  cases found : parts.any (·.has u) with
  | true =>
    obtain ⟨q,mem,yes⟩ := List.any_eq_true.mp found
    have included : q ∈ parts.filter (·.has u) := List.mem_filter.mpr ⟨mem,yes⟩
    cases h : parts.filter (·.has u) with
    | nil => rw [h] at included; cases included
    | cons x xs => rw [h] at cap; simp at cap ⊢; omega
  | false =>
    cases h : parts.filter (·.has u) with
    | nil => simp
    | cons x xs =>
      have mem : x ∈ parts.filter (·.has u) := h ▸ List.Mem.head _
      have yes := List.mem_filter.mp mem
      have : parts.any (·.has u) = true := List.any_eq_true.mpr ⟨x,yes⟩
      simp_all

end Obligations.Audit.SetoffChunkConsistency
