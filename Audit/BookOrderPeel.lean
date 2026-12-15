import Audit.BookOrderLinear
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline

def incoming (es : List Edge) (a : Event) := es.any fun x => decide (x.2 = a)
def peel (es : List Edge) := es.filter fun x => incoming es x.1

def prioritize (es : List Edge) (r : Relation) (x : Edge) :=
  if incoming es x.1 = incoming es x.2 then r x else incoming es x.2

theorem priority_linear (es : List Edge) (r : Relation) (ok : Linear r) :
    Linear (prioritize es r) := by
  constructor
  · intro a; simp [prioritize,ok.irrefl]
  · intro a b ne
    cases x : incoming es a <;> cases y : incoming es b <;>
      simp [prioritize,x,y,ok.total a b ne]
  intro a b c
  cases x : incoming es a <;> cases y : incoming es b <;> cases z : incoming es c <;>
    simp [prioritize,x,y,z] <;> exact ok.trans a b c

def respects (r : Relation) (es : List Edge) := ∀ x ∈ es, r x = true

theorem lift (es : List Edge) (r : Relation) (h : respects r (peel es)) :
    respects (prioritize es r) es := by
  intro x m
  have yes : incoming es x.2 = true := List.any_eq_true.mpr ⟨x,m,by simp⟩
  cases hx : incoming es x.1 with
  | false => simp [prioritize,hx,yes]
  | true => simpa [prioritize,hx,yes] using h x (List.mem_filter.mpr ⟨m,hx⟩)

def schedule : Nat → List Edge → Option Relation
  | 0, [] => some (clocked numeric)
  | 0, _::_ => none
  | _+1, [] => some (clocked numeric)
  | n+1, x::xs => (schedule n (peel (x::xs))).map (prioritize (x::xs))

theorem sound (n : Nat) (es : List Edge) (r : Relation) (h : schedule n es = some r) :
    Linear r ∧ respects r es := by
  induction n generalizing es r with
  | zero =>
    cases es with
    | nil => cases Option.some.inj h; exact ⟨fallback,by simp [respects]⟩
    | cons => contradiction
  | succ n ih =>
    cases es with
    | nil => cases Option.some.inj h; exact ⟨fallback,by simp [respects]⟩
    | cons x xs =>
      rw [schedule] at h
      cases eq : schedule n (peel (x::xs)) with
      | none => rw [eq] at h; contradiction
      | some t =>
        rw [eq] at h
        cases Option.some.inj h
        exact ⟨priority_linear _ _ (ih _ _ eq).1,lift _ _ (ih _ _ eq).2⟩
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
