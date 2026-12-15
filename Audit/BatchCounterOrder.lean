import Audit.BatchCounterBands

namespace Obligations.Audit.BatchCounterOrder
open BatchCounterBands BatchSetoffBands BatchSetoffTrace BatchPayments Setoff
variable {P : Type}

/-- Вспомогательная нумерация для проверки общей пассивной стороны.
Адреса активных единиц всегда проверяются по исходным проводкам. -/
def number (id : String) (used : Nat) : List Match → List Match
  | [] => []
  | m::ms => {m with activeStart := used} :: number id (used+m.units) ms

theorem counted (id : String) (used : Nat) (ms : List Match) :
    units id (number id used ms) = units id ms := by
  induction ms generalizing used with
  | nil => rfl
  | cons m ms ih =>
    by_cases h : m.declaration = id
    · rw [number,cons_units id m ms h,cons_units id {m with activeStart := used} _ h,ih]
    · simpa only [number,units,List.filter,(beq_eq_false_iff_ne _ _).mpr h] using ih (used+m.units)

theorem identified (id : String) (used lo n : Nat) (ms : List Match)
    (ok : packed id used lo n n (number id used ms) = true) :
    ∀ m ∈ ms, m.declaration = id := by
  induction ms generalizing used lo with
  | nil => simp
  | cons m ms ih =>
    simp only [number,packed,Bool.and_eq_true,beq_iff_eq] at ok
    intro x h
    rcases List.mem_cons.mp h with eq|tail
    · subst x; exact ok.1.1.1.1.1
    · exact ih _ _ ok.2 x tail

theorem unchanged (id : String) (used : Nat) (ms : List Match) (u : Nat) :
    Match.unitCount (number id used ms) false u = Match.unitCount ms false u := by
  induction ms generalizing used with
  | nil => rfl
  | cons m ms ih =>
    simp only [number,Match.unitCount,List.filter,Bool.false_eq_true,if_false,Match.passivePart] at *
    split <;> simp [ih]

def blocks : Nat → List (Posting P) → List Block
  | _,[] => []
  | used,v::vs =>
    {v.row with entries := number v.row.id used v.row.entries} ::
      blocks (used+v.row.amount) vs

def actual (vs : List (Posting P)) := vs.map Posting.row

theorem total (used : Nat) (vs : List (Posting P)) :
    sum Block.amount (blocks used vs) = sum Block.amount (actual vs) := by
  induction vs generalizing used with
  | nil => rfl
  | cons v vs ih =>
    rw [blocks,sum,ih]
    simp only [actual,List.map,sum,Block.amount,counted]

theorem sameDay (used day : Nat) (vs : List (Posting P)) :
    BatchSetoffDates.applied day (blocks used vs) = BatchSetoffDates.applied day (actual vs) := by
  induction vs generalizing used with
  | nil => rfl
  | cons v vs ih =>
    rw [blocks,BatchSetoffDates.applied,ih]
    simp only [actual,List.map,BatchSetoffDates.applied,Block.amount,counted]

theorem sameUnits (used : Nat) (vs : List (Posting P)) (u : Nat) :
    Match.unitCount (journal (blocks used vs)) false u =
    Match.unitCount (journal (actual vs)) false u := by
  induction vs generalizing used with
  | nil => rfl
  | cons v vs ih =>
    rw [blocks,journal,BatchSetoffBands.append,ih,unchanged]
    simp only [actual,List.map,journal,BatchSetoffBands.append]

theorem tagged [DecidableEq P] (cash : Nat → Nat) (face since used : Nat) (vs : List (Posting P))
    (ok : checked cash face face since used (blocks used vs)) : names vs := by
  induction vs generalizing used since with
  | nil => simp [names]
  | cons v vs ih =>
    rw [blocks,checked] at ok
    intro x mem
    rcases List.mem_cons.mp mem with eq|tail
    · subst x; exact identified _ _ _ _ _ ok.2.2.1
    · have h := ok.2.2.2
      simp only [Block.amount,counted] at h
      exact ih _ _ h x tail
end Obligations.Audit.BatchCounterOrder
