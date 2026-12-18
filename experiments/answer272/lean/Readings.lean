import InterestProof
import Review

/-! Особые чтения. Отдельный факт может разрешить узкий вопрос при
открытом документе. Для конфликтующих фактов он не меняет статус приёма. -/
namespace Ledger.Reading
open Narrow
set_option autoImplicit false
set_option maxHeartbeats 5000000

def Timed (d c : Nat) := 15 ≤ d ∧ d + 2 ≤ c
instance timeDec (d c : Nat) : Decidable (Timed d c) := by unfold Timed; infer_instance

/-- Вариант события отмечен истиной. При сверке конфликта нет
установленного приоритета записей о событии и о его отсутствии. -/
def compatible (event noEvent : Bool) (b : Bool) : Prop :=
  event = noEvent ∨ b = event

def outcome (d c : Nat) (b : Bool) : Nat :=
  if Timed d c ∧ b = false then 1 else 0

theorem time_rule (d c : Nat) :
    (between 15 d (c-2) && atMost 2 c) = decide (Timed d c) := by
  apply Bool.eq_iff_iff.mpr
  simp [between,atMost,Timed]
  omega

theorem summary078 (t : Time) (day e a : Nat) :
    byFacts (factsP078 t day e a askP078) = noticeView day t.cut e a := by
  simp only [factsP078]
  split <;> rfl

theorem all078 (t : Time) (day : Nat) (e a : Bool) (u : Nat) :
    byFacts (factsP078 t day (bit e) (bit a) askP078) = readOne u ↔
    ∀ b, compatible e a b → outcome day t.cut b = u := by
  rw [summary078]
  unfold noticeView
  simp only [time_rule]
  by_cases h : Timed day t.cut <;> cases e <;> cases a <;>
    simp [compatible,outcome,bit,h,on,readOne,Interest.for_bools] <;> omega

theorem conflict078 (t : Time) (day : Nat) : admissible (factsP078 t day 1 1 askP078) = false :=
  rfl

/-- P203. Исходы для отсутствия заключения, заключения против
делимости и заключения в её пользу. Здесь рассматриваются лишь
обозначенные пороки. -/
def passesPrice (defect : Nat) (decision : Option Bool) :=
  if defect = 1 ∧ decision = some true then 1 else 0

theorem price_knowledge (d u : Nat) (_bad : d ≠ 0) :
    (∀ e, passesPrice d e = u) ↔ d ≠ 1 ∧ u = 0 := by
  constructor
  · intro h
    have a := h none
    have b := h (some true)
    simp [passesPrice] at a b
    split at b <;> omega
  · rintro ⟨h,rfl⟩ e
    simp [passesPrice,h]

theorem all203 (t : Time) (d u : Nat) (bad : d ≠ 0)
    (effective : 10 ≤ t.cut) (blind : t.seen < 22) :
    byFacts (factsP203 t d 1 askP203) = readOne u ↔
      ∀ e, passesPrice d e = u := by
  rw [price_knowledge _ _ bad]
  have now : live t 10 = true := decide_eq_true effective
  have later : visible t 22 = false := by simp [visible,atMost];omega
  by_cases isOne : d = 1
  · subst d
    change byFacts (factsP203 t 1 1 askP203) = _ ↔ _
    have h : byFacts (factsP203 t 1 1 askP203) = .unknown := by
      simp only [factsP203,now,later];rfl
    rw [h];simp [readOne]
  · have h : byFacts (factsP203 t d 1 askP203) = readOne 0 := by
      simp [factsP203,now,later,off,on,bad,isOne,openCase,byFacts,common,image,Menu.all,rule,bit]
    rw [h];simp [readOne,isOne];omega

theorem same_document203 :
    let s := [[0,0,0,0,1,0,0]]
    answer (P203 [1,20,0,20,0,0,1,1]) s = some .unknown ∧
    answer (P203 [1,20,0,20,0,0,2,1]) s = some (readOne 0) ∧
    answer (P203 [1,20,0,20,0,0,3,1]) s = some (readOne 0) :=
  ⟨rfl,rfl,rfl⟩

/-- Пара действие и остаток при двух одновременно применимых
основаниях для отказа. Выбора одного из мотивов не сделано. -/
theorem reasons140 (t : Time) (pause : Nat) :
    let g := factsP140 t 4 0 pause askP140
    admissible g = false ∧
    accepts g [[3,0,1,0]] = false ∧ accepts g [[3,1,0,0]] = false ∧
    byFacts g = .value (.pair 3 0) ∧
    askP140 [3,0,1,0] = byFacts g ∧ askP140 [3,1,0,0] = byFacts g :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem F10 : answer (P111 [1,6,0,6,0,0,3,6,1,0]) [[2100,1500,1,1]] =
    some (.value (.pair 2100 1500)) := rfl

theorem F14 :
    byFacts (P157 [1,3,0,3,0,0,1,80,1]) = .unknown ∧
    byFacts (P157 [1,3,0,3,0,1,1,80,1]) = readOne 55 ∧
    byFacts (P157 [1,3,0,3,0,2,1,80,1]) = readOne 80 ∧
    byFacts (P157 [1,3,0,3,0,0,1,20,1]) = readOne 25 :=
  ⟨rfl,rfl,rfl,rfl⟩
end Ledger.Reading
