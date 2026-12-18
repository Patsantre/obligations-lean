import Narrow
import Review
import Remedies

/-! Внешние пределы профилей. Для P133 неизвестный момент допускает
любой порядковый номер в дне. Для F06 и F18 учитываются дополнительные
факты, отсутствующие в сокращённых записях. -/
namespace Ledger.Events
open Narrow
set_option autoImplicit false
set_option maxHeartbeats 5000000

def Slot (raw actual : Nat) : Prop := raw = 9 ∨ raw = actual

theorem possible_order (x y : Nat) :
    (∃ a b, Slot x a ∧ Slot y b ∧ a ≤ b) ↔
    (x = 9 ∨ y = 9 ∨ x ≤ y) := by
  unfold Slot
  constructor
  · rintro ⟨a,b,hx,hy,e⟩; omega
  · rintro (h|h|h)
    · exact ⟨0,y,Or.inl h,Or.inr rfl,by omega⟩
    · exact ⟨x,x,Or.inr rfl,Or.inl h,by omega⟩
    · exact ⟨x,y,Or.inr rfl,Or.inr rfl,h⟩

theorem all_orders (x y : Nat) :
    (∀ a b, Slot x a → Slot y b → a ≤ b) ↔
    (x ≠ 9 ∧ x ≤ (if y = 9 then 0 else y)) := by
  unfold Slot
  constructor
  · intro h
    have hx : x ≠ 9 := by
      intro e
      have := h (y+1) y (Or.inl e) (Or.inr rfl)
      omega
    refine ⟨hx,?_⟩
    split
    · rename_i z; exact h x 0 (Or.inr rfl) (Or.inl z)
    · exact h x y (Or.inr rfl) (Or.inr rfl)
  · rintro ⟨h,a⟩ i j b c
    split at a <;> omega

theorem possible_early (x y : Nat) :
    (x = 9 ∨ y = 9 ∨ x ≤ y) ↔
    (y == 9 || atMost (if x == 9 then 0 else x) y) = true := by
  simp [atMost]
  split <;> omega

theorem exact_bounds (x y : Nat) :
    let low := (x != 9 && atMost x (if y == 9 then 0 else y))
    let high := (y == 9 || atMost (if x == 9 then 0 else x) y)
    (low = true ↔ ∀ a b, Slot x a → Slot y b → a ≤ b) ∧
    (high = true ↔ ∃ a b, Slot x a ∧ Slot y b ∧ a ≤ b) ∧
    byFacts (factsP133 ⟨14,0,15,0,0⟩ x y askP133) =
      .value (.pair (put low 400) (put high 400)) := by
  refine ⟨?_,((possible_order x y).trans (possible_early x y)).symm,?_⟩
  · simp [all_orders,atMost]
  · have cap (b : Bool) : min 400 (put b 400) = put b 400 := by cases b <;> rfl
    let low := (x != 9 && atMost x (if y == 9 then 0 else y))
    let high := (y == 9 || atMost (if x == 9 then 0 else x) y)
    change View.value (.pair (min 400 (put low 400)) (min 400 (put high 400))) = _
    rw [cap,cap]

theorem F12 :
    let cover := fun c i a => byFacts (P133 [1,c,0,15,0,0,i,a])
    cover 14 9 9 = .value (.pair 0 400) ∧
    cover 14 2 1 = .value (.pair 0 0) ∧ cover 14 2 2 = .value (.pair 400 400) ∧
    cover 14 2 3 = .value (.pair 400 400) ∧ cover 14 0 9 = .value (.pair 400 400) ∧
    cover 13 9 9 = .value (.pair 0 0) ∧ cover 15 9 9 = .value (.pair 400 400) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- F06. Один и тот же договор, известна именно принятая стоимость,
перечислены последовательные срезы. Отказ окончательный. Пауза
обязательства не погашает, здесь не определяется её правомерность. -/
def compatibleSale (final : Bool) (cancel : Nat) (accepted : List Nat) : Bool :=
  accepted.all (fun a => atMost (a + put final cancel) 40)
theorem whole_sale (n : Nat) (accepted : List Nat) :
    compatibleSale true n accepted = true ↔ ∀ x ∈ accepted, x + n ≤ 40 := by
  simp [compatibleSale,atMost,put,List.all_eq_true]

theorem F06 :
    compatibleSale true 20 [20] = true ∧ compatibleSale true 20 [20,40] = false ∧
    compatibleSale true 20 [20,20] = true ∧ compatibleSale false 20 [20,40] = true ∧
    accepts (P081 [1,2,0,2,0,0,2,10,10,1]) [[1,0,1,10]] = true :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- F18. В пределах двух равных сумм и одного периода 24..26 факты
о предмете второй статьи независимы от её отличающегося номера.
Кодирование 0 — та же потеря, 1 — другая, 2 — не выяснено.
Коллизия самих номеров представляет отдельный дефект оформления. -/
def loss (ref obj : Nat) : Gate :=
  if ref = 3 then halt .evidence
  else if obj > 2 then halt .outside
  else openCase (refineFact obj (fun fresh =>
    rule [zero,mark (600 + put fresh 600),unit])) askP212

theorem references (n k object : Nat) (hn : n ≠ 3) (hk : k ≠ 3) :
    loss n object = loss k object := by simp [loss,hn,hk]

theorem F18 :
    let a := [[0,600,1]]
    let b := [[0,1200,1]]
    answer (loss 77 0) a = some (readOne 600) ∧
    answer (loss 77 1) b = some (readOne 1200) ∧
    answer (loss 77 2) (a ++ b) = some .divided ∧
    accepts (loss 77 2) b = false ∧
    accepts (P212 [1,26,0,30,0,0,2,1300,1]) b = true ∧
    accepts (P212 [1,26,0,30,0,0,1,1300,1]) [[1,0,0]] = true ∧
    byFacts (P212 [1,26,0,30,0,0,1,1300,1]) = .unknown :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Ledger.Events
