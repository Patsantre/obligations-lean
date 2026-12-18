import Audit.BookPackageTests
namespace B5.Survivor
open Obligations Obligations.Audit BookPackage
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- В договоре только цена и работы. Проверяем ровно эти две позиции
без нового предположения о том, как должно выглядеть заключение. -/
def both := ["цена","работы"]
def neither := (false,false,true,true)

theorem orig : flags both (some true) 20 20 = .error .severabilityEvidence ∧
    flags both (some false) 20 20 = .error .severabilityEvidence ∧
    flags both none 20 20 = .ok neither :=
  ⟨rfl,rfl,rfl⟩

theorem everyFinding (e : Option Bool) :
    flags both e 20 22 = .ok neither ∧ flags both e 20 24 = .ok neither := by
  cases e with
  | none => exact ⟨rfl,rfl⟩
  | some x => cases x <;> exact ⟨rfl,rfl⟩

theorem actualRelevance :
    flags ["работы"] (some true) 20 22 = .ok (true,false,false,true) ∧
    flags ["работы"] (some false) 20 22 = .ok neither ∧
    flags ["цена"] (some true) 20 22 = .ok (false,true,true,false) ∧
    flags ["цена"] (some false) 20 22 = .ok neither :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem evidenceTime :
    flags both (some true) 10 17 = .ok (true,true,false,false) ∧
    flags both (some true) 10 18 = .error .severabilityEvidence ∧
    flags both (some true) 10 21 = .error .severabilityEvidence ∧
    flags both (some true) 10 22 = .ok neither ∧
    flags both (some true) 8 22 = .ok (false,false,false,false) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem found {K : Type} [DecidableEq K] (t : K) (bad : List K)
    (ht : t ∈ bad) : bad.contains t = true := by
  induction bad with
  | nil => cases ht
  | cons s ss ih =>
    rcases List.mem_cons.mp ht with rfl|h
    · simp [List.contains,List.elem]
    · simp [List.contains,List.elem] at *
      split <;> first | rfl | exact ih h

/-- Пустой остаток допустимых предметов нельзя оживить заключением.
Включение ещё одного незатронутого предмета нарушает предпосылку. -/
theorem noSurvivor {K : Type} [DecidableEq K] (ids bad : List K)
    (allBad : ∀ t ∈ ids, t ∈ bad) (e : Bool) :
    (e && ids.any fun t => !bad.contains t) = false := by
  by_cases h : e = true
  · rw [h]; simp only [Bool.true_and]
    apply Bool.eq_false_iff.mpr
    intro ha
    obtain ⟨t,ht,p⟩ := List.any_eq_true.mp ha
    have k : bad.contains t = true := found t bad (allBad t ht)
    simp [k] at p
  · simp [Bool.eq_false_iff.mpr h]

theorem wider :
    (["цена","работы","иная обязанность"].any fun t => !both.contains t) = true :=
  rfl
end B5.Survivor
