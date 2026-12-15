import Audit.BookHellyEvidence
namespace Obligations.Audit.BookHelly
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
open BookBasis BookFill BookFill.ChargeTests BookChronology
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable {J : Type} (journal : J → Lawsuits String String)

structure Bounds where
  low : Nat
  high : Nat
  least : Int
  most : Int

def inside (b : Bounds) : Pair → Bool
  | (some x,some y) => decide (b.low ≤ x ∧ x ≤ b.high ∧ b.least ≤ y ∧ y ≤ b.most)
  | _ => false

def med (x y z : Int) := max (min x y) (min (max x y) z)

def merge (x y z : Pair) : Pair :=
  (some (med (x.1.getD 0) (y.1.getD 0) (z.1.getD 0)).toNat,
    some (med (x.2.getD 0) (y.2.getD 0) (z.2.getD 0)))

def between (l u x : Int) := l ≤ x ∧ x ≤ u

theorem median (l u x y z : Int)
    (h : between l u x ∧ between l u y ∨ between l u y ∧ between l u z ∨
      between l u z ∧ between l u x) : between l u (med x y z) := by
  unfold between at *
  unfold med
  omega

def allowed (b : Bounds) (v : Pair) :=
  v.1.isSome = true ∧ v.2.isSome = true ∧
    between (max 12 (b.low : Int)) (min 39 (b.high : Int)) (v.1.getD 0) ∧
    between (max 0 b.least) (min 30 b.most) (v.2.getD 0)

theorem box (b : Bounds) (v : Pair) :
    (v ∈ space .awaiting ∧ inside b v = true) ↔ allowed b v := by
  rw [space_exact true false true true .deathFirst,contract,pending_range105]
  rcases v with ⟨_|x,_|y⟩ <;> simp [allowed,inside,admittedDifference,between] <;> omega

variable (bounds : J → Bounds)
local notation "Tst" => fun j => inside (bounds j)

theorem preserves : stable (accepts .awaiting (Tst)) merge := by
  intro i x y z h
  simp only [accepts,box] at h ⊢
  have a := median (max 12 ((bounds i).low : Int)) (min 39 ((bounds i).high : Int))
    (x.1.getD 0) (y.1.getD 0) (z.1.getD 0)
    (by rcases h with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
        · exact .inl ⟨u.2.2.1,v.2.2.1⟩
        · exact .inr (.inl ⟨u.2.2.1,v.2.2.1⟩)
        exact .inr (.inr ⟨u.2.2.1,v.2.2.1⟩))
  refine ⟨rfl,rfl,?_,median _ _ (x.2.getD 0) (y.2.getD 0) (z.2.getD 0) ?_⟩
  · simp only [merge,Option.getD,between] at a ⊢
    rw [Int.toNat_of_nonneg (by omega)]
    exact a
  rcases h with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · exact .inl ⟨u.2.2.2,v.2.2.2⟩
  · exact .inr (.inl ⟨u.2.2.2,v.2.2.2⟩)
  exact .inr (.inr ⟨u.2.2.2,v.2.2.2⟩)

theorem intervals105 :
    simultaneous part objected intact yes seq .awaiting (Tst) journal ↔
      ∀ i j, ∃ v, explains part objected intact yes seq .awaiting (Tst) journal [i,j] v :=
  local105 _ _ _ _ _ _ _ _ merge (preserves bounds)

end Obligations.Audit.BookHelly
