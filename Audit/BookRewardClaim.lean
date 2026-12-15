import Audit.BookRewardOrigin
namespace Obligations.Audit.BookReward
open Formation
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {P : Type}

variable [DecidableEq P]
/- Полный список соперничающих версий об одном получателе. Неизвестность
по второй версии препятствует однозначному выводу по первой. -/
def status (f : File P) (k : Kind) (cut seen : Moment) (p : P) :=
  if f.debtor = p then some false else assess (origin f k "" p) cut seen

def select (f : File P) (k : Kind) (cut seen : Moment) (xs : List P) (p : P) :=
  decide (p ∈ xs) && decide (status f k cut seen p = some true) &&
    xs.all (fun c => decide (c = p ∨ status f k cut seen c = some false))

def possible (f : File P) (k : Kind) (cut seen : Moment) (xs : List P) (c : P) :=
  c ∈ xs ∧ status f k cut seen c ≠ some false

theorem separate (f : File P) (k : Kind) (cut seen : Moment) (xs : List P) (c : P)
    (h : possible f k cut seen xs c) : f.debtor ≠ c := by
  intro e
  exact h.2 (by simp [status,e])

theorem select_exact (f : File P) (k : Kind) (cut seen : Moment) (xs : List P) (p : P) :
    select f k cut seen xs p = true ↔
      p ∈ xs ∧ status f k cut seen p = some true ∧
      BookParties.certain f.debtor (.perform f.amount) (possible f k cut seen xs) p := by
  rw [BookParties.known_exact _ _ _ (separate f k cut seen xs)]
  simp only [select,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨⟨m,e⟩,h⟩
    exact ⟨m,e,fun c hc => ((h c hc.1).resolve_right hc.2).symm⟩
  rintro ⟨m,e,h⟩
  refine ⟨⟨m,e⟩,fun c hc => ?_⟩
  by_cases no : status f k cut seen c = some false
  · exact Or.inr no
  exact Or.inl (h c ⟨hc,no⟩).symm

theorem unique (f : File P) (k : Kind) (cut seen : Moment) (xs : List P) (p q : P)
    (a : select f k cut seen xs p = true) (b : select f k cut seen xs q = true) : p = q := by
  obtain ⟨_,_,u⟩ := (select_exact ..).mp a
  obtain ⟨m,e,_⟩ := (select_exact ..).mp b
  exact (BookParties.known_exact _ _ _ (separate f k cut seen xs) p).mp u q ⟨m,by simp [e]⟩

theorem empty (f : File P) (k : Kind) (cut seen : Moment) (p : P) :
    select f k cut seen [] p = false := by simp [select]

end Obligations.Audit.BookReward
