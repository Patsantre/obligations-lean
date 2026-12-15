import Audit.BookOrderUniversal
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline

def cash (x : Lot) : Event := (x.sold,2*x.id)
def assignment (t : Moment) (ref : Nat) : Event := (t,2*ref+1)
def comparison (t : Moment) (ref : Nat) (x : Lot) : Edge :=
  (cash x,assignment t ref)

theorem separate (t : Moment) (ref : Nat) (x : Lot) : cash x ≠ assignment t ref := by
  intro eq
  have bad : 2*x.id = 2*ref+1 := congrArg Prod.snd eq
  omega

theorem decide_event (t : Moment) (ref : Nat) (r : Relation) (ok : chronological r) (x : Lot) :
    includeAt t (r ∘ comparison t ref) x = r (cash x,assignment t ref) := by
  by_cases e : x.sold = t
  · simp [includeAt,e,comparison,Moment.before]
  have prior := fixed ok (cash x,assignment t ref) (.inl e)
  rw [prior]
  simp [includeAt,e,stamped,cash,assignment]

def atTransfer (xs : List Lot) (t : Moment) (ref : Nat) (r : Relation) :=
  total (xs.filter fun x => r (cash x,assignment t ref))

theorem exact_amount (xs : List Lot) (t : Moment) (ref n : Nat)
    (r : Relation) (ok : chronological r) :
    accepts ⟨xs,t,comparison t ref,n⟩ r ↔ atTransfer xs t ref r = n := by
  have eq := funext (decide_event t ref r ok)
  simp only [accepts,amount,atTransfer,eq]
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
