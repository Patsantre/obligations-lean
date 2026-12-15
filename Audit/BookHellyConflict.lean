import Audit.BookHellyRun
namespace Obligations.Audit.BookHelly
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
open BookBasis BookFill BookFill.ChargeTests BookChronology
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable {J : Type} (journal : J → Lawsuits String String)

variable (bounds : J → Bounds) (extra : J → Nat → Nat → Bool)
variable (a : J) (l : List J)
local notation "T" => test bounds extra

def rejects (v : Pair) (k : J) :=
  !(decide (12 ≤ v.1.getD 0)) || !((T) k v)

def conflict :=
  let i := pick (xCap bounds) a l
  let j := pick (yCap bounds) a l
  ((a::l).find? (rejects bounds extra (peak bounds a l))).map (fun k => (i,j,k))

theorem found (f : J → Bool) (xs : List J) :
    (xs.find? f = none ↔ ∀ x ∈ xs, f x = false) ∧
    ∀ y, xs.find? f = some y → y ∈ xs ∧ f y = true := by
  induction xs with
  | nil => simp [List.find?]
  | cons x xs ih =>
    cases e : f x <;> simp [List.find?,e,ih.1]
    · intro y h
      exact ⟨Or.inr (ih.2 _ h).1,(ih.2 _ h).2⟩


theorem negative :
    conflict bounds extra a l = none ↔ check bounds extra a l = true := by
  simp only [conflict,Option.map_eq_none',(found ..).1]
  cases h : check bounds extra a l
  · constructor
    · intro no
      have h₁ : 12 ≤ xCap bounds (pick (xCap bounds) a l) := by
        have := no a (.head _)
        simp [rejects] at this
        exact this.1
      have h₂ : ∀ k ∈ a::l, (T) k (peak bounds a l) = true := by
        intro k m
        have := no k m
        simp [rejects] at this
        exact this.2
      simp [check,h₁,List.all_eq_true.mpr h₂] at h
    simp
  simp only [check,Bool.and_eq_true,decide_eq_true_iff,List.all_eq_true] at h
  apply iff_of_true _ rfl
  intro k m
  have e : 12 ≤ (peak bounds a l).1.getD 0 := h.1
  simp [rejects,e,h.2 k m]

theorem witness (up : rising extra) (i j k : J)
    (e : conflict bounds extra a l = some (i,j,k)) :
    i ∈ a::l ∧ j ∈ a::l ∧ k ∈ a::l ∧
      ¬ ∃ v, explains part objected intact yes seq .awaiting (T) journal [i,j,k] v := by
  unfold conflict at e
  cases h : (a::l).find? (rejects bounds extra (peak bounds a l)) with
  | none => simp [h] at e
  | some w =>
    simp [h] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    obtain ⟨m,g⟩ := (found ..).2 w h
    obtain ⟨mi,x⟩ := minimum (xCap bounds) a l
    obtain ⟨mj,y⟩ := minimum (yCap bounds) a l
    refine ⟨mi,mj,m,?_⟩
    rintro ⟨v,sc,f⟩
    have b := (space_exact part objected intact yes seq .awaiting v).mpr sc
    have u := top bounds extra up _ _ w
      ⟨v,⟨b,(f _ (.head _)).1⟩,⟨b,(f _ (.tail _ (.head _))).1⟩,b,(f _ (.tail _ (.tail _ (.head _)))).1⟩
      (x w m) (y w m)
    have lo := ((exact_value ..).mp u).1
    have yes : (T) w (peak bounds a l) = true := u.2
    have lower : 12 ≤ (peak bounds a l).1.getD 0 := lo
    simp [rejects,lower,yes] at g

end Obligations.Audit.BookHelly
