import Audit.BookSpreadPrice
namespace Obligations.Audit.BookSpread
open Damages Damages.Cover
open CoverDamageExamples (endWork)
open Surety (Moment)

structure Row where
  side : Side
  base : Nat
  actual : Nat
  damages : Nat

def matchesRow (x : Row) (s : Nat) :=
  spread x.side x.base x.actual s = .ok x.damages

def minimum (x : Row) :=
  if x.side == .buy && x.damages == 0 then 0
  else if x.side == .buy then 2*x.base+x.damages-x.actual else 2*x.base-x.damages-x.actual

theorem floor (x : Row) (s : Nat) (h : matchesRow x s) :
    minimum x ≤ s ∧ ∀ t, minimum x ≤ t → t ≤ s → matchesRow x t := by
  simp only [matchesRow,formula,Except.ok.injEq] at *
  cases a : x.side <;> by_cases z : x.damages = 0 <;> simp [minimum,a,z] at h ⊢ <;> (try constructor) <;> intros <;> omega

def lower : List Row → Nat
  | [] => 0
  | x::xs => max (minimum x) (lower xs)

theorem bound (xs : List Row) (s : Nat) :
    lower xs ≤ s ↔ ∀ x ∈ xs, minimum x ≤ s := by
  induction xs with
  | nil => simp [lower]
  | cons x xs ih => simp [lower,Nat.max_le,ih]

def check (xs : List Row) :=
  xs.all fun x => (spread x.side x.base x.actual (lower xs)).toOption == some x.damages

theorem exact (xs : List Row) : check xs = true ↔ ∃ s, ∀ x ∈ xs, matchesRow x s := by
  simp [check,formula,List.all_eq_true,Except.toOption]
  constructor
  · intro h
    exact ⟨lower xs,fun x m => by simpa [matchesRow,formula] using h x m⟩
  rintro ⟨s,h⟩ x m
  have b := (bound xs s).mpr (fun y n => (floor y s (h y n)).1)
  have := (floor x s (h x m)).2 _ ((bound xs _).mp (Nat.le_refl _) x m) b
  simpa [matchesRow,formula] using this

theorem opposite :
    check [⟨.buy,100,130,20⟩,⟨.sell,100,100,10⟩] = true ∧
    check [⟨.buy,100,130,20⟩,⟨.sell,100,100,11⟩] = false := by constructor <;> rfl

end Obligations.Audit.BookSpread
