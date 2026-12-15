import Audit.BatchAfterCalendar

namespace Obligations.Audit.BatchSetoffBands
open Setoff

def units (id : String) (ms : List Match) :=
  (ms.filter (·.declaration == id)).foldl (fun n m => n + m.units) 0

private theorem shift (ms : List Match) (acc : Nat) :
    ms.foldl (fun n m => n + m.units) acc = acc + ms.foldl (fun n m => n + m.units) 0 := by
  induction ms generalizing acc with
  | nil => simp
  | cons m ms ih =>
    simp only [List.foldl_cons]
    rw [ih (acc+m.units),ih (0+m.units)]
    omega

theorem cons_units (id : String) (m : Match) (ms : List Match) (eq : m.declaration = id) :
    units id (m::ms) = m.units + units id ms := by
  simp only [units,List.filter,eq,beq_self_eq_true,List.foldl_cons,Nat.zero_add]
  exact shift _ _

/-- В опубликованном результате пары идут по порядку проведения.
Проверяем каждую пару, включая границы и номер заявления. -/
def packed (id : String) (a b active passive : Nat) : List Match → Bool
  | [] => true
  | m::ms =>
    m.declaration == id && m.activeStart == a && m.passiveStart == b &&
    decide (m.activeStart + m.units ≤ active) && decide (m.passiveStart + m.units ≤ passive) &&
    packed id (a+m.units) (b+m.units) active passive ms

variable (id : String) (a b active passive : Nat) (ms : List Match)

theorem bound (ha : a ≤ active) (hb : b ≤ passive)
    (ok : packed id a b active passive ms = true) :
    a + units id ms ≤ active ∧ b + units id ms ≤ passive := by
  induction ms generalizing a b with
  | nil => exact ⟨ha,hb⟩
  | cons m ms ih =>
    rw [packed] at ok
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨eq,x⟩,y⟩,p⟩,q⟩,tail⟩ := ok
    obtain ⟨le,lt⟩ := ih _ _ (by omega) (by omega) tail
    rw [cons_units id m ms eq]
    omega

theorem coverage (side : Bool) (u : Nat) (ok : packed id a b active passive ms = true) :
    let lo := if side then a else b
    Match.unitCount ms side u = if lo ≤ u ∧ u < lo + units id ms then 1 else 0 := by
  induction ms generalizing a b with
  | nil => simp [Match.unitCount,units]; split <;> split <;> omega
  | cons m ms ih =>
    rw [packed] at ok
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨eq,x⟩,y⟩,_⟩,_⟩,valid⟩ := ok
    have tail := ih _ _ valid
    rw [cons_units id m ms eq]
    cases side <;>
      simp only [Match.unitCount,List.filter,Match.activePart,Match.passivePart,
        Subsidiary.Portion.has,Bool.false_eq_true,if_false,if_true,x,y] at tail ⊢ <;>
      split <;> simp_all <;> split <;> split <;> omega

theorem append (xs ys : List Match) (side : Bool) (u : Nat) :
    Match.unitCount (xs ++ ys) side u =
      Match.unitCount xs side u + Match.unitCount ys side u := by
  induction xs with
  | nil => simp [Match.unitCount]
  | cons x xs ih =>
    simp only [Match.unitCount,List.cons_append,List.filter] at ih ⊢
    split <;> simp [ih,Nat.succ_add]

end Obligations.Audit.BatchSetoffBands
