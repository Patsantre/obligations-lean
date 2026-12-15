import Audit.BookLifeTests
namespace Obligations.Audit.BookLife
open BookFill.ChargeTests BookDiagnosis.Positive
open PersonalLiquidationConsistency (Sequence)
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

variable (part objected intact yes : Bool) (seq : Sequence)
variable (t : BookSanctions.Terms String String) (x : Option Nat) (gap : Option Int)
variable (f : Facts) (ask : History → Nat → Prop)
local notation "Raw" => identical t part objected intact yes seq x gap f
local notation "Net" => staged t part objected intact yes seq x gap f
local notation "OK" => BookGround.audit105 t part objected intact yes seq x gap

def single (y : History) (n : Nat) := fun z m => z = y ∧ m = n

theorem one :
    Net ask ↔ OK ∧ ∀ y n, ask y n → Net (single y n) := by
  simp only [staged_iff,single]
  constructor
  · rintro ⟨ok,h⟩
    refine ⟨ok,fun y n mem => ⟨ok,?_⟩⟩
    rintro _ _ ⟨rfl,rfl⟩
    exact h _ _ mem
  exact fun h => ⟨h.1,fun y n mem => (h.2 y n mem).2 y n ⟨rfl,rfl⟩⟩

theorem two :
    Raw ask ↔ OK ∧ ∀ y n z m, ask y n → ask z m → Raw (BookEffective.two y n z m) := by
  simp only [identical_iff]
  constructor
  · rintro ⟨⟨ok,legal,agree⟩,known⟩
    refine ⟨ok,?_⟩
    intro y n z m a b
    have sub (u v) (h : BookEffective.two y n z m u v) : ask u v := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact a
      exact b
    exact ⟨⟨ok,fun u v h => legal u v (sub u v h),
      fun u v i j h g => agree u v i j (sub u v h) (sub i j g)⟩,
      fun u v h => known u v (sub u v h)⟩
  rintro ⟨ok,pairs⟩
  refine ⟨⟨ok,?_,?_⟩,?_⟩
  · exact fun y n h => (pairs y n y n h h).1.2.1 y n (.inl ⟨rfl,rfl⟩)
  · exact fun y n z m h g => (pairs y n z m h g).1.2.2 y n z m (.inl ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩)
  exact fun y n h => (pairs y n y n h h).2 y n (.inl ⟨rfl,rfl⟩)

theorem discrepancy (ok : Net ask) :
    Raw ask ↔
    (∀ y n, ask y n → min (key y).collectible (key y).lower ≤ n) ∧
    ∀ y n z m, ask y n → ask z m → key y = key z → n = m := by
  rw [staged_iff] at ok
  rw [identical_iff]
  constructor
  · exact fun h => ⟨fun y n r => (h.1.2.1 y n r).1,h.1.2.2⟩
  exact fun h => ⟨⟨ok.1,fun y n r => ⟨h.1 y n r,(ok.2 y n r).2⟩,h.2⟩,
    fun y n r => (ok.2 y n r).1⟩

theorem unique (ok : Net ask) (y : History) (n k : Nat) (a : ask y n) (b : ask y k) :
    n = k := by
  rw [staged_iff] at ok
  exact Option.some.inj ((ok.2 y n a).1.symm.trans (ok.2 y k b).1)

def enlarged : Facts := {third with amendment := some (change 2400 false)}
def start := {suit with principalClaimed := 400}
def early : History := [start,suit]
def late : History := [start,fourth]

theorem mismatch :
    key early = key late ∧ key early = ⟨500,400,1100,0⟩ ∧
    result enlarged early = .amount 500 ∧ result enlarged late = .amount 400 :=
  ⟨rfl,rfl,rfl,rfl⟩

def conflict := BookEffective.two early 500 late 400

theorem minimal105 (ok : OK) :
    identical t part objected intact yes seq x gap enlarged (single early 500) ∧
    identical t part objected intact yes seq x gap enlarged (single late 400) ∧
    ¬ identical t part objected intact yes seq x gap enlarged conflict ∧
    staged t part objected intact yes seq x gap enlarged conflict := by
  have a := mismatch.2.1
  have b := mismatch.1.symm.trans a
  simp only [identical_iff,staged_iff]
  constructor
  · refine ⟨⟨ok,?_,?_⟩,?_⟩
    · rintro _ _ ⟨rfl,rfl⟩
      rw [a]; decide
    · rintro _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ _
      rfl
    rintro _ _ ⟨rfl,rfl⟩
    exact congrArg cap mismatch.2.2.1
  constructor
  · refine ⟨⟨ok,?_,?_⟩,?_⟩
    · rintro _ _ ⟨rfl,rfl⟩
      rw [b]; decide
    · rintro _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ _
      rfl
    rintro _ _ ⟨rfl,rfl⟩
    exact congrArg cap mismatch.2.2.2
  constructor
  · intro h
    have no := h.1.2.2 early 500 late 400 (.inl ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩) mismatch.1
    contradiction
  refine ⟨ok,?_⟩
  rintro _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨congrArg cap mismatch.2.2.1, Nat.le_refl _⟩
  exact ⟨congrArg cap mismatch.2.2.2,by rw [b]; decide⟩

end Obligations.Audit.BookLife
