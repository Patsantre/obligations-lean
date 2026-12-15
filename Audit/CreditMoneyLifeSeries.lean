import Audit.CreditMoneyLifeStep

namespace Obligations.Audit.CreditMoneyLifeSeries
open CreditMoneyCatalog CreditMoneyLife CreditMoneyLifeStep
open CreditMoneyRegistry (Reading)
open Surety
variable {P : Type} [DecidableEq P] {k : Key P}

def run (s : Reading) : Option Moment → State k → List (Slice P) → Option (List (State k))
  | _,_,[] => some []
  | prev,p,x::xs => do
    let q ← advance s prev p x
    let tail ← run s (some x.time) q xs
    return q :: tail

def path (s : Reading) : Option Moment → State k → List (Slice P) → List (State k) → Prop
  | _,_,[],[] => True
  | prev,p,x::xs,q::qs => valid s prev p x q ∧ path s (some x.time) q xs qs
  | _,_,_,_ => False

theorem computed (s : Reading) (prev : Option Moment) (p : State k)
    (xs : List (Slice P)) (qs : List (State k)) :
    run s prev p xs = some qs ↔ path s prev p xs qs := by
  induction xs generalizing prev p qs with
  | nil => cases qs <;> simp [run,path]
  | cons x xs ih =>
    rw [run]
    cases h : advance s prev p x with
    | none =>
      cases qs with
      | nil => simp [path]
      | cons q qs => simp [path,← CreditMoneyLifeStep.exact,h]
    | some q =>
      cases qs with
      | nil =>
        cases run s (some x.time) q xs <;> simp [path]
      | cons r rs =>
        rw [path,← CreditMoneyLifeStep.exact,h,← ih]
        cases g : run s (some x.time) q xs <;> by_cases e : q = r <;> simp_all

def later (t : Option Moment) (x : Slice P) := t.elim true (fun u => u.before x.time)

def chronological : Option Moment → List (Slice P) → Bool
  | _,[] => true
  | t,x::xs => later t x && chronological (some x.time) xs

def check (s : Reading) (xs : List (Slice P)) :=
  chronological none xs &&
    (keys xs).all (fun j => (run s none (State.waiting (k := j)) xs).isSome)

abbrev Results (xs : List (Slice P)) := (i : Index (keys xs)) → List (State i.val)

def joint (s : Reading) (xs : List (Slice P)) (o : Results xs) :=
  chronological none xs = true ∧ ∀ i, path s none .waiting xs (o i)

theorem exact (s : Reading) (xs : List (Slice P)) :
    check s xs = true ↔ ∃ o, joint s xs o := by
  rw [check,Bool.and_eq_true,List.all_eq_true]
  constructor
  · rintro ⟨clock,ok⟩
    have read (i : Index (keys xs)) : (run s none (State.waiting (k := i.val)) xs).isSome = true :=
      ok _ i.property
    refine ⟨fun i => (run s none (State.waiting (k := i.val)) xs).get (read i),clock,?_⟩
    intro i
    apply (computed ..).mp
    exact (Option.some_get _).symm
  rintro ⟨o,clock,h⟩
  refine ⟨clock,fun j m => ?_⟩
  have v := (computed ..).mpr (h ⟨j,m⟩)
  change run s none (State.waiting (k := j)) xs = some _ at v
  rw [v]
  rfl

theorem unique (s : Reading) (xs : List (Slice P)) (o r : Results xs)
    (a : joint s xs o) (b : joint s xs r) : o = r := by
  funext i
  exact Option.some.inj (((computed ..).mpr (a.2 i)).symm.trans ((computed ..).mpr (b.2 i)))

end Obligations.Audit.CreditMoneyLifeSeries
