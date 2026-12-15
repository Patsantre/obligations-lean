import Audit.CreditMoneyCatalog

namespace Obligations.Audit.CreditMoneyScan
open CreditMoneyCatalog CreditMoneyHistory CreditOperationBalance CreditOperationReview
open Discharge Surety
variable {P : Type} [DecidableEq P]

inductive Reason where
  | absent
  | duplicate
  | outside
  | unlinked
  | failure (issue : Damages.Issue String)

structure Fault (P : Type) where
  time : Moment
  key : Key P
  reason : Reason

abbrev Entry (x : Slice P) (k : Key P) := {r : Row x.book x.time x.posts // r.key = k}

def read (x : Slice P) (k : Key P) : Except Reason (Entry x k) :=
  match a : review x.book k x.time x.posts with
  | .error e =>
    match x.book.duties.filter (·.target == k) with
    | [] => .error .absent
    | [_] => .error (.failure e)
    | _ => .error .duplicate
  | .ok none =>
    match x.book.findDuty k with
    | .error e => .error (.failure e)
    | .ok d => if inScope x.time d then .error .unlinked else .error .outside
  | .ok (some u) =>
    match h : x.book.history k x.time x.time with
    | .error e => .error (.failure e)
    | .ok c =>
      match g : assess x.book k x.time x.posts with
      | .error e => .error (.failure e)
      | .ok r =>
        match d : x.book.remaining k x.time x.time with
        | .error e => .error (.failure e)
        | .ok n => .ok ⟨⟨k,c,r,n,u,h,g,d,a⟩,rfl⟩

theorem returns (x : Slice P) (k : Key P) (e : Entry x k) : read x k = .ok e := by
  obtain ⟨⟨j,c,r,n,u,h,g,d,a⟩,eq⟩ := e
  change j = k at eq
  subst j
  unfold read
  repeat first | split | simp_all only [Except.ok.injEq,Option.some.injEq] <;> done | contradiction
  apply congrArg
  apply Subtype.eq
  exact sameKey _ _ _ _ _ rfl

theorem duty (x : Slice P) (k : Key P) (e : Entry x k) :
    ∃ d, x.book.duties.filter (·.target == k) = [d] := by
  have check := e.val.checked
  rw [e.property,review] at check
  obtain ⟨d,h,_⟩ := (LedgerInsert.seq ..).mp check
  unfold Book.findDuty at h
  split at h
  · exact ⟨_,by assumption⟩
  contradiction

def missing (x : Slice P) (k : Key P) : Option (Fault P) :=
  match read x k with
  | .ok _ => none
  | .error e => some ⟨x.time,k,e⟩

theorem success (x : Slice P) (k : Key P) :
    missing x k = none ↔ Nonempty (Entry x k) := by
  constructor
  · unfold missing
    split
    · exact fun _ => ⟨by assumption⟩
    intro h; contradiction
  rintro ⟨e⟩
  rw [missing,returns x k e]

def first (f : A → Option B) : List A → Option B
  | [] => none
  | a::xs => match f a with
    | some e => some e
    | none => first f xs

theorem clear (f : A → Option B) (xs : List A) :
    first f xs = none ↔ ∀ x ∈ xs, f x = none := by
  induction xs with
  | nil => simp [first]
  | cons x xs ih => cases h : f x <;> simp [first,h,ih]

def scan (xs : List (Slice P)) := first (fun x => first (missing x) (keys xs)) xs

theorem complete (xs : List (Slice P)) :
    scan xs = none ↔ ∀ x ∈ xs, ∀ k ∈ keys xs, Nonempty (Entry x k) := by
  simp only [scan,clear,success]

end Obligations.Audit.CreditMoneyScan
