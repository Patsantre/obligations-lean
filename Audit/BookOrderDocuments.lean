import Audit.BookOrderCount
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Portfolio
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P)
    (vs : I → Input P) (ids : List I)

local notation "keysAt" => keyOf vs (reference ∘ vs)

def reported (value : ClaimTransferConsistency.Result P) : Sale :=
  ⟨value.holderLeft + value.retainedLeft,value.holderLeft⟩

theorem document_sale (r : Relation) (ok : explains ds keysAt r) (i : I) :
    (fromDocument (chosen ds keysAt r ok) policy i).map reported =
      some (lotOf (proposed ds policy i)) := by
  let files := chosen ds keysAt r ok
  let b := certified files policy i
  have signed : fromDocument files policy i =
      some (assignedValue (initial b.source.p b.deal b.order b.data) b.deal) := b.signed
  rw [signed,← computed ds keysAt policy r ok]
  change some (reported (assignedValue (initial b.source.p b.deal b.order b.data) b.deal)) =
    some (lotOf (Fixed.entryOf b))
  simp only [reported,assignedValue,Fixed.balance,lotOf]
  have q : (Fixed.entryOf b).terms.2.2.2.2.2 = b.deal.quantity := rfl
  rw [q]
  simp only [Option.some.injEq,Sale.mk.injEq]
  exact ⟨Nat.add_sub_of_le (Nat.min_le_right _ _),trivial⟩

end Portfolio
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
