import Audit.BookFixedJoint
namespace Obligations.Audit.BookFill.Sales.Timed
open Consistency Composition BookReadings BookChronology Identity Events Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P]
open Origin
variable {a : Archive P} {rows : List (Notice String)}
  (ds : I → Issue a rows sarbash) (f : Policy P)
local notation "S" => applyPolicy (submissions ds) f
local notation "C" => fun i => updated (certified ds f i)
local notation "H" => historiesFrom C
local notation "M" => simultaneous105 C (links C) H (ties S)
namespace Fixed

structure Input (P : Type) where
  payment : ConsecutivePayments String P
  cut : Moment
  day : Nat
  limit : Nat
  deal : Resale String P
  order : Order

def readEntry (rows : List (Notice String)) (v : Input P) :=
  (compute v.payment rows v.cut v.day v.limit v.deal v.order).map
    fun u => extract v.payment u.1 v.deal v.order

def agrees (x y : Entry P) : Bool :=
  if x.key = y.key then decide (x.terms = y.terms ∧ (x.gross = y.gross ∨
    (x.gross ≤ x.pool.originalCreditor ∧ y.gross ≤ x.pool.originalCreditor))) else true

def pass (x y : Option (Entry P)) : Bool :=
  match x,y with
  | some l,some r => agrees l r
  | _,_ => false

variable (ids : List I) (edge : I → I → Bool)
def conflicts (es : I → Option (Entry P)) :=
  (ids.bind fun i => ids.map fun j => (i,j)).filter
    fun pair => edge pair.1 pair.2 && !pass (es pair.1) (es pair.2)

theorem found (es : I → Option (Entry P)) (i j : I) :
    (i,j) ∈ conflicts ids edge es ↔
      (i ∈ ids ∧ j ∈ ids) ∧ edge i j = true ∧ pass (es i) (es j) = false := by
  simp only [conflicts,List.mem_filter,Composition.member_bind,List.mem_map,
    Prod.mk.injEq,Bool.and_eq_true,show ∀ x : Bool, (!x) = true ↔ x = false from by intro x; cases x <;> decide]
  constructor
  · rintro ⟨⟨_,hi,_,hj,rfl,rfl⟩,ok⟩
    exact ⟨⟨hi,hj⟩,ok⟩
  rintro ⟨⟨hi,hj⟩,ok⟩
  exact ⟨⟨i,hi,j,hj,rfl,rfl⟩,ok⟩

theorem agrees_exact (x y : Entry P) : agrees x y = true ↔ (x.key = y.key → compatible x y) := by
  unfold agrees compatible
  split <;> rename_i eq <;> simp [eq]

def describes (vs : I → Input P) :=
  ∀ i, let b := certified ds f i
    vs i = ⟨b.source.p,b.source.cut,b.source.day,b.limit,b.deal,b.order⟩

theorem computed (vs : I → Input P) (h : describes ds f vs) (i : I) :
    readEntry rows (vs i) = some (entries ds f i) := by
  have input := h i
  dsimp only at input
  rw [input]
  let t := (ds i).trial
  have run := ((ds i).trace _ (selection _ t.valid (f (courtId t.q))).1).1
  exact congrArg (Option.map (fun u : Summary String P × Nat =>
    extract (certified ds f i).source.p u.1 (ds i).deal (ds i).order)) run

end Fixed
end Obligations.Audit.BookFill.Sales.Timed
