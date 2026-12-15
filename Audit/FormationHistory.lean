import Audit.FormationCheck

namespace Obligations.Audit.FormationHistory
open Formation FormationCheck CreditMoneyCatalog CreditMoneyScan
open CreditMoneyRegistry (Reading)
open Surety
variable {P : Type} [DecidableEq P]

def firstUse (k : Key P) : Option Moment → List (Slice P) → Option (Option Moment × Slice P)
  | _,[] => none
  | prev,x::xs => if k ∈ references x.book x.posts then some (prev,x)
    else firstUse k (some x.time) xs

theorem first_iff (k : Key P) (prev : Option Moment) (xs : List (Slice P)) :
    (firstUse k prev xs).isSome = true ↔ k ∈ keys xs := by
  rw [covered]
  induction xs generalizing prev with
  | nil => simp [firstUse]
  | cons x xs ih =>
    rw [firstUse]
    split
    · rename_i h
      exact ⟨fun _ => ⟨x,.head _,h⟩,fun _ => rfl⟩
    rename_i no
    rw [ih]
    constructor
    · rintro ⟨z,m,h⟩
      exact ⟨z,.tail _ m,h⟩
    rintro ⟨z,m,h⟩
    rcases List.mem_cons.mp m with rfl|e
    · contradiction
    exact ⟨z,e,h⟩

def issueAt (os : Sources P) (k : Key P) (prev : Option Moment) (x : Slice P) :
    Option FormationCheck.Issue :=
  match lookup os k with
  | .error e => some e
  | .ok o =>
    match CreditMoneyScan.read x k with
    | .error r => some (.unreadable r)
    | .ok e => test o prev x e

theorem issue_iff (os : Sources P) (k : Key P) (prev : Option Moment) (x : Slice P) :
    issueAt os k prev x = none ↔
      ∃ o, only os k o ∧ ∃ e : Entry x k, anchored o prev x e := by
  constructor
  · rw [issueAt]
    split
    · intro h; contradiction
    rename_i o found
    split
    · intro h; contradiction
    rename_i e _
    exact fun h => ⟨o,(lookup_iff ..).mp found,e,(test_iff ..).mp h⟩
  rintro ⟨o,h,e,t⟩
  simp only [issueAt,(lookup_iff ..).mpr h,returns x k e]
  exact (test_iff ..).mpr t

def problem (os : Sources P) (xs : List (Slice P)) (k : Key P) :=
  match firstUse k none xs with
  | none => some FormationCheck.Issue.missing
  | some (t,x) => issueAt os k t x

def grounded (os : Sources P) (xs : List (Slice P)) (k : Key P) :=
  ∃ t x, firstUse k none xs = some (t,x) ∧
    ∃ o, only os k o ∧ ∃ e : Entry x k, anchored o t x e

theorem grounded_iff (os : Sources P) (xs : List (Slice P)) (k : Key P) :
    problem os xs k = none ↔ grounded os xs k := by
  unfold grounded problem
  cases h : firstUse k none xs with
  | none => simp
  | some z =>
    obtain ⟨t,x⟩ := z
    simp [issue_iff]
    constructor
    · exact fun w => ⟨t,x,⟨rfl,rfl⟩,w⟩
    rintro ⟨_,_,⟨rfl,rfl⟩,w⟩
    exact w

/-- Реестр оснований задан именно для проверяемого дела и периода. -/
def check (os : Sources P) (s : Reading) (xs : List (Slice P)) :=
  CreditMoneyLifeSeries.check s xs &&
  os.all (fun o => decide (o.target ∈ keys xs)) &&
  (keys xs).all (fun k => (problem os xs k).isNone)

def joint (os : Sources P) (s : Reading) (xs : List (Slice P))
    (out : CreditMoneyLifeSeries.Results xs) :=
  CreditMoneyLifeSeries.joint s xs out ∧
  (∀ o ∈ os, o.target ∈ keys xs) ∧ ∀ k ∈ keys xs, grounded os xs k

theorem exact (os : Sources P) (s : Reading) (xs : List (Slice P)) :
    check os s xs = true ↔ ∃ out, joint os s xs out := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    Option.isNone_iff_eq_none,grounded_iff,CreditMoneyLifeSeries.exact]
  constructor
  · rintro ⟨⟨⟨out,h⟩,listed⟩,proof⟩
    exact ⟨out,h,listed,proof⟩
  rintro ⟨out,h,listed,proof⟩
  exact ⟨⟨⟨out,h⟩,listed⟩,proof⟩

end Obligations.Audit.FormationHistory
