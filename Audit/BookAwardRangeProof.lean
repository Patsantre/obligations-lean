import Audit.BookAwardStages
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
open PersonalLiquidationConsistency (Sequence)
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
variable (part objected intact yes : Bool) (seq : Sequence)
variable (e : Edit) (cash k : Nat)
local notation "D" => allocation e cash
local notation "A" => awardDue e cash k
local notation "J" => junior e cash

def beforeRival := min 500 (900 - J)

def possibleDue (n : Nat) :=
  ∃ k, k ≤ 150 ∧ awardData D k n

theorem dueRange (all : span allCredits 1 601) (live : J < 1000) (n : Nat) :
    possibleDue e cash n ↔ beforeRival e cash - 150 ≤ n ∧ n ≤ beforeRival e cash := by
  unfold beforeRival
  constructor
  · rintro ⟨k,ok,out⟩
    have eq := awardUnique out (awardPaid e cash k all ok live)
    rw [eq,due_eq]
    omega
  rintro ⟨lo,hi⟩
  let t := min 500 (900 - J) - n
  have ok : t ≤ 150 := by dsimp [t]; omega
  refine ⟨t,ok,?_⟩
  have data := awardPaid e cash t all ok live
  have eq : awardDue e cash t = n := by rw [due_eq]; dsimp [t]; omega
  rwa [eq] at data

theorem certainDue (all : span allCredits 1 601) (live : J < 1000) (n : Nat) :
    (∀ k, k ≤ 150 → awardData D k n) ↔ 900 ≤ J ∧ n = 0 := by
  constructor
  · intro h
    have a := awardUnique (h 0 (by decide)) (awardPaid e cash 0 all (by decide) live)
    have b := awardUnique (h 150 (by decide)) (awardPaid e cash 150 all (by decide) live)
    rw [due_eq] at a b
    omega
  rintro ⟨bound,rfl⟩ k ok
  have x := awardPaid e cash k all ok live
  rw [due_eq,show min 500 (900 - J) - k = 0 by omega] at x
  exact x

theorem observedCredit (all : span allCredits 1 601) (live : J < 1000)
    (n : Nat) (pos : 0 < n) (ok : k ≤ 150) :
    awardData D k n ↔ n + k = beforeRival e cash := by
  have h := awardPaid e cash k all ok live
  unfold beforeRival
  rw [due_eq] at h
  constructor
  · intro data
    have := awardUnique data h
    omega
  intro eq
  rwa [← eq,Nat.add_sub_cancel] at h

local notation "Old" => activeAward part objected intact yes seq e cash
local notation "New" => updatedAward part objected intact yes seq e cash
local notation "Paid" => closedAward part objected intact yes seq e cash

theorem preserve350 (all : span allCredits 1 601) :
    (k ≤ 150 ∧ Old k continued) ↔ priced e ∧ J ≤ 550 ∧ k = 550 - max 400 J := by
  constructor
  · rintro ⟨ok,out⟩
    obtain ⟨price,eq⟩ := (fixedAward_iff _ _ _ _ _ _ _ _ all ok).mp out
    have := (awardBounds e cash k ok).1.mp eq
    exact ⟨price,by omega,by omega⟩
  rintro ⟨price,le,eq⟩
  have ok : k ≤ 150 := by omega
  exact ⟨ok,(fixedAward_iff _ _ _ _ _ _ _ _ all ok).mpr
    ⟨price,(awardBounds e cash k ok).1.mpr (by omega)⟩⟩

theorem continuationRange (all : span allCredits 1 601) :
    ((∃ k, k ≤ 150 ∧ New k) ↔ priced e ∧ J < 900) ∧
    ((∀ k, k ≤ 150 → New k) ↔ priced e ∧ J < 750) := by
  have spec (a : Nat) (ok : a ≤ 150) : New a ↔ priced e ∧ J + a < 900 := by
    rw [updatedAward_iff _ _ _ _ _ _ _ _ all ok,(awardBounds e cash a ok).2.1]
  constructor
  · constructor
    · rintro ⟨a,ok,h⟩
      obtain ⟨price,lt⟩ := (spec a ok).mp h
      exact ⟨price,by omega⟩
    rintro ⟨price,lt⟩
    exact ⟨0,by decide,(spec 0 (by decide)).mpr ⟨price,lt⟩⟩
  constructor
  · intro h
    obtain ⟨price,lt⟩ := (spec 150 (by decide)).mp (h 150 (by decide))
    exact ⟨price,by omega⟩
  rintro ⟨price,lt⟩ a ok
  exact (spec a ok).mpr ⟨price,by omega⟩

theorem settlementRange (all : span allCredits 1 601) :
    ((∃ k, k ≤ 150 ∧ Paid k) ↔ priced e ∧ 750 ≤ J ∧ J < 1000) ∧
    ((∀ k, k ≤ 150 → Paid k) ↔ priced e ∧ 900 ≤ J ∧ J < 1000) := by
  have spec (a : Nat) (ok : a ≤ 150) : Paid a ↔ priced e ∧ J < 1000 ∧ 900 ≤ J + a := by
    rw [closedAward_iff _ _ _ _ _ _ _ _ all ok,(awardBounds e cash a ok).2.2.1]
  constructor
  · constructor
    · rintro ⟨a,ok,h⟩
      obtain ⟨price,lt,ge⟩ := (spec a ok).mp h
      exact ⟨price,by omega,lt⟩
    rintro ⟨price,ge,lt⟩
    exact ⟨150,by decide,(spec 150 (by decide)).mpr ⟨price,lt,by omega⟩⟩
  constructor
  · intro h
    obtain ⟨price,lt,ge⟩ := (spec 0 (by decide)).mp (h 0 (by decide))
    exact ⟨price,ge,lt⟩
  rintro ⟨price,ge,lt⟩ a ok
  exact (spec a ok).mpr ⟨price,lt,by omega⟩

theorem unresolvedPath (all : span allCredits 1 601) :
    ((∃ k, k ≤ 150 ∧ New k) ∧ (∃ k, k ≤ 150 ∧ Paid k)) ↔
      priced e ∧ 750 ≤ J ∧ J < 900 := by
  rw [(continuationRange _ _ _ _ _ _ _ all).1,(settlementRange _ _ _ _ _ _ _ all).1]
  constructor
  · rintro ⟨⟨p,lt⟩,_,ge,_⟩
    exact ⟨p,ge,lt⟩
  rintro ⟨p,ge,lt⟩
  exact ⟨⟨p,lt⟩,p,ge,by omega⟩

end Obligations.Audit.BookEarlySale
