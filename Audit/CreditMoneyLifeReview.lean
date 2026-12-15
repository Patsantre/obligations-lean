import Audit.CreditMoneyLifeBalance

namespace Obligations.Audit.CreditMoneyLifeReview
open CreditMoneyCatalog CreditMoneyLife CreditMoneyLifeStep CreditMoneyLifeSeries
open CreditMoneyRegistry (Reading)
open Surety
variable {P : Type} [DecidableEq P] {k : Key P}

inductive Problem where
  | order
  | unreadable (why : CreditMoneyScan.Reason)
  | earlierGap (opens : Moment)
  | omitted (book calculated : Nat)
  | returned
  | changedOpening (old new : Moment)
  | insufficient (available reduction : Nat)
  | allocation

structure Finding (P : Type) where
  time : Moment
  target : Option (Key P)
  problem : Problem

def explain (p : State k) (x : Slice P) : Problem :=
  match p, CreditMoneyScan.read x k with
  | .live v r, .error .absent =>
    if k ∈ references x.book x.posts then .unreadable .absent
    else .omitted (CreditMoneyReplay.due v.frame ()) (r ()).due
  | _, .error e => .unreadable e
  | .waiting, .ok e => .earlierGap (opens (single x k e))
  | .archived, .ok _ => .returned
  | .live u r, .ok e =>
    let v := single x k e
    let d := CreditMoneyVersions.change u v ()
    let cap := (r ()).due + d.rise
    if opens u ≠ opens v then .changedOpening (opens u) (opens v)
    else if cap < d.fall then .insufficient cap d.fall
    else .allocation

def inspect (s : Reading) : Option Moment → State k → List (Slice P) → Option (Finding P)
  | _,_,[] => none
  | prev,p,x::xs =>
    match advance s prev p x with
    | none => some ⟨x.time,some k,explain p x⟩
    | some q => inspect s (some x.time) q xs

theorem inspected (s : Reading) (t : Option Moment) (p : State k) (xs : List (Slice P)) :
    inspect s t p xs = none ↔ (run s t p xs).isSome = true := by
  induction xs generalizing t p with
  | nil => simp [inspect,run]
  | cons x xs ih =>
    rw [inspect,run]
    cases advance s t p x with
    | none => simp
    | some q =>
      simp only [ih]
      cases e : run s (some x.time) q xs <;> simp [e]

def dates : Option Moment → List (Slice P) → Option (Finding P)
  | _,[] => none
  | prev,x::xs =>
    if later prev x then dates (some x.time) xs else some ⟨x.time,none,.order⟩

theorem clock (t : Option Moment) (xs : List (Slice P)) :
    dates t xs = none ↔ chronological t xs = true := by
  induction xs generalizing t with
  | nil => simp [dates,chronological]
  | cons x xs ih => cases h : later t x <;> simp [dates,chronological,h,ih]

def review (s : Reading) (xs : List (Slice P)) :=
  match dates none xs with
  | some e => some e
  | none => CreditMoneyScan.first (fun j => inspect s none (State.waiting (k := j)) xs) (keys xs)

theorem exact (s : Reading) (xs : List (Slice P)) :
    review s xs = none ↔ ∃ o, joint s xs o := by
  rw [← CreditMoneyLifeSeries.exact,check,Bool.and_eq_true,← clock,List.all_eq_true]
  cases h : dates none xs <;> simp [review,h,CreditMoneyScan.clear,inspected]

end Obligations.Audit.CreditMoneyLifeReview
