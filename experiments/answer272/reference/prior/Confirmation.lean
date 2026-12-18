import Recipient

/-!
Условия строк 44, 60 и 61 в scripts/meaning.py. Применимы после допуска
и проверки ведомости. Подтверждение относится к подлинной записи
получателя. Оно не служит входом Recipient.readU для нового вычисления U.
none означает остановку, some [] сохраняет открытый вопрос.
-/
namespace Confirmation
open Obligations.Audit Obligations.Audit.Trial272 SubjectB.Dockets B5
set_option autoImplicit false

def compatible (a raw : Vector) : Prop := a = [] ∨ a = raw
instance (a raw : Vector) : Decidable (compatible a raw) := by
  unfold compatible
  infer_instance

/-- first0 и u0 относятся к подтверждению получателя. -/
def literal (first0 u0 raw first : Vector) : Option Vector :=
  if first0 = first then
    if compatible first raw ∧ compatible u0 raw then some u0 else none
  else none

theorem exactly (first0 u0 raw first y : Vector) :
    literal first0 u0 raw first = some y ↔
      first0 = first ∧ compatible first raw ∧ compatible u0 raw ∧ u0 = y := by
  unfold literal
  split
  · split <;> simp_all
  · simp_all

theorem fixed (first0 u0 raw first y : Vector)
    (ok : literal first0 u0 raw first = some y) : y = u0 :=
  ((exactly ..).mp ok).2.2.2.symm

/-- Достаточные и необходимые условия совпадения U с независимо
прочитанным значением при уже пройденном первом фильтре. -/
theorem transfer (first0 u0 raw first outcome : Vector) (valid : compatible first raw) :
    literal first0 u0 raw first = some outcome ↔
      first0 = first ∧ compatible u0 raw ∧ u0 = outcome := by
  rw [exactly]
  simp [valid]

/-- Пример T17744. Обе ведомости дают открытое первое чтение.
Здесь используется кодировка v+1, поэтому 201 в поле означает 200.
Полнота пар сумм проверяется отдельно в Specimens.bothPossibilities. -/
theorem retainedOpen :
    let actual := [[2,200,200],[2,201,201]]
    let foreign := [[2,200,200]]
    let old := [(0,[2],[1,2])]
    let v := [1,4,0,4,0,0,1,2,3,0]
    let f := Recipient.project old [] [2] (actual++actual)
    let g := Recipient.project old [] [2] (foreign++foreign)
    let r := Recipient.project [] [] [2] (foreign++foreign)
    let u := Recipient.readU 219 v f actual actual
    let x := Recipient.readU 219 v g foreign foreign
    f = [] ∧ g = [] ∧ u = [] ∧ r = [201] ∧
      literal f u r g = some [] ∧ x = [201] ∧ literal f u r g ≠ some x := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,by decide⟩

end Confirmation
#print axioms Confirmation.exactly
#print axioms Confirmation.fixed
#print axioms Confirmation.transfer
#print axioms Confirmation.retainedOpen
