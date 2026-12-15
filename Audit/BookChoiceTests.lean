import Audit.BookChoiceExtend
namespace Obligations.Audit.BookFill.ChargeTests
open BookSanctionTests BookReadings Events
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

variable (delta : Observed)
local notation "Open" => scenarios pending delta (Or.inl rfl) BookSanctionTests.before
local notation "Small" => scenarios tiny delta (Or.inr (Or.inl rfl)) tiny_ok
local notation "Filed" => scenarios policy delta (Or.inr (Or.inr rfl)) checked

theorem pending105 (i : Bool) (n : Nat) :
    attained Open i (some n) ↔ 12 ≤ n ∧ n ≤ 39 := by
  rw [attained_exact]
  have ok : BookSanctions.allowed (ctx pending) (some n) ↔ 12 ≤ n ∧ n ≤ 39 :=
    BookSanctions.unfiled _ BookSanctionTests.before rfl _
  cases i <;> exact ok

theorem filed105 (i : Bool) (x : Option Nat) : attained Filed i x ↔ x = some 16 := by
  rw [attained_exact]
  have ok := BookSanctions.filed _ checked (doc := doc 16) rfl (n := 16) rfl x
  cases i <;> exact ok

theorem open_minimum105 (i : Bool) (x : Option Nat) : attained Small i x ↔ x = none := by
  rw [attained_exact]
  have ok : BookSanctions.allowed (ctx tiny) x ↔ x = none := by
    rw [BookSanctions.unfiled _ tiny_ok rfl]
    cases x
    · exact iff_of_true trivial rfl
    exact iff_of_false (fun h => h) (by intro h; cases h)
  cases i <;> exact ok

theorem pair105 (n m : Nat) :
    (∃ f, Events.joint (applyPolicy Open f) ∧ (applyPolicy Open f false).penalty = some n ∧
      (applyPolicy Open f true).penalty = some m) ↔ 12 ≤ n ∧ n ≤ 39 ∧ n = m := by
  constructor
  · rintro ⟨f,w,l,h⟩

    have allowed := (exact_at Open false _).mp ⟨f,w,l⟩
    have range : 12 ≤ n ∧ n ≤ 39 :=
      (BookSanctions.unfiled _ BookSanctionTests.before rfl _).mp allowed
    have eq (k) : (applyPolicy Open f k).court = ctx pending := by
      rw [show (applyPolicy Open f k).court = ((Open) k).q from ((Open) k).court _ _]
      cases k <;> rfl
    have same : Origin.courtKey (applyPolicy Open f false) = Origin.courtKey (applyPolicy Open f true) := by
      unfold Origin.courtKey
      rw [eq,eq]
    refine ⟨range.1,range.2,Option.some.inj ?_⟩
    rw [← l,← h,selected,selected,same,eq,eq]
  rintro ⟨lo,hi,rfl⟩
  let f : Policy String := fun _ => some n
  have ok : BookSanctions.allowed (ctx pending) (some n) :=
    (BookSanctions.unfiled _ BookSanctionTests.before rfl _).mpr ⟨lo,hi⟩
  have pick (i : Bool) : (applyPolicy Open f i).penalty = some n := by
    have yes : BookSanctions.allowed ((Open) i).q (some n) := by cases i <;> exact ok
    exact (((Open) i).value _ (selection _ ((Open) i).valid (some n)).1).trans
      ((selection _ ((Open) i).valid (some n)).2 yes)
  exact ⟨f,Events.all_choices Open f,pick false,pick true⟩

end Obligations.Audit.BookFill.ChargeTests
