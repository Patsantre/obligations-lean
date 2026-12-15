import Obligations.SuretyDeadline
import Lean.Elab.Term
namespace Obligations.Audit.BookBands
open Surety.Deadline

-- Ссылки на внутренние функции библиотеки. Равенства ниже проверяет ядро Lean.
open Lean in
elab "deadlineImpl%" id:ident : term => do
  let n := Name.num `_private.Obligations.SuretyDeadline 0 ++ `Obligations.Surety.Deadline ++ id.getId
  return mkConst n

abbrev sweep := deadlineImpl% scan
abbrev place := deadlineImpl% insertBand

theorem sweep_nil (p c : Nat) : sweep p c [] = 0 := rfl
theorem sweep_cons (p c : Nat) (x : Band) (xs : List Band) :
    sweep p c (x::xs) = min p x.past - max c x.first +
      sweep p (max c (min p x.past)) xs := rfl

theorem place_nil (x : Band) : place x [] = [x] := rfl
theorem place_cons (a b : Band) (xs : List Band) :
    place a (b::xs) = if a.first ≤ b.first then a::b::xs else b::place a xs := rfl

def ordered (bs : List Band) := bs.foldr place []

theorem implementation (u : Band) (bs : List Band) :
    coveredUnits u bs = sweep u.past u.first (ordered bs) := by rfl

def sorted : List Band → Prop
  | [] => True
  | a :: xs => (∀ b ∈ xs, a.first ≤ b.first) ∧ sorted xs

theorem placed (a b : Band) (xs : List Band) :
    a ∈ place b xs ↔ a = b ∨ a ∈ xs := by
  induction xs with
  | nil => simp [place_nil]
  | cons c xs ih =>
    rw [place_cons]
    split <;> simp only [List.mem_cons,ih]
    exact or_left_comm

theorem preserves (b : Band) (xs : List Band) (h : sorted xs) : sorted (place b xs) := by
  induction xs with
  | nil => simp [place_nil,sorted]
  | cons c xs ih =>
    rw [place_cons]
    rw [sorted] at h
    split
    · next e =>
      rw [sorted,sorted]
      refine ⟨?_,h⟩
      intro a mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact e
      exact Nat.le_trans e (h.1 a m)
    · next e =>
      rw [sorted]
      refine ⟨?_,ih h.2⟩
      intro a mem
      rcases (placed ..).mp mem with rfl|m
      · omega
      exact h.1 _ m

theorem ordered_spec (xs : List Band) :
    sorted (ordered xs) ∧ ∀ x, x ∈ ordered xs ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨trivial,fun _ => Iff.rfl⟩
  | cons b xs ih =>
    change sorted (place b (ordered xs)) ∧ _
    refine ⟨preserves _ _ ih.1,?_⟩
    intro x
    change x ∈ place b (ordered xs) ↔ _
    rw [placed,ih.2,List.mem_cons]

end Obligations.Audit.BookBands
