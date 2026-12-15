import Audit.BookTimed
namespace Obligations.Audit.BookFill.Sales.Timed
open Consistency Composition BookReadings BookChronology Identity Events Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P]

structure Record (Id P : Type) [DecidableEq Id] [DecidableEq P] where
  source : Identity.Case Id P sarbash
  rows : List (Notice Id)
  limit : Nat
  data : Summary Id P
  deal : Resale Id P
  facts : DealFacts Id P
  order : Order
  read : calculate source.p rows source.cut source.day limit = some data
  grouped : source.out = receive data.base data.first.sold.day
    (portionAt (Summary.pool source.p data) data.lots deal order)
  valid : ResaleOK source.p (portionAt (Summary.pool source.p data) data.lots deal order)
    deal data.first.sold.day source.cut
  signed : sameDocument source.p (portionAt (Summary.pool source.p data) data.lots deal order)
    deal source.cut facts

variable (a : Record Id P)
local notation "C" => a.source
local notation "S" => a.data
local notation "B" => Summary.pool a.source.p a.data
local notation "L" => a.data.lots
local notation "D" => portionAt B L a.deal a.order

def updated : Identity.Case Id P sarbash := by
  have eq := unchanged a.data.base B L
  refine detail C (Summary.posted a.source.p S) a.data.amount ?_ ?_ ?_
    ((calculate_exact ..).mp a.read).final
  · rw [a.grouped]; exact eq.1
  · rw [a.grouped]; exact eq.2.1
  rw [a.grouped]
  exact congrArg (·.id) eq.2.2.1

theorem transfer :
    Witness ClaimTransferConsistency.model
      (assigned (updated a).p D a.deal) (result B L a.deal a.order) ∧
    atMove (document (updated a).p D a.deal (updated a).cut a.facts) =
      some (result B L a.deal a.order) :=
  ⟨(assignment_exact _ _ _ _ _ a.valid _).mpr rfl,a.signed⟩

theorem settled (x : Lot) (mem : x ∈ L) :
    accounts (updated a).out x.sold.day =
      (splitAll B (through x.sold.day L)).remaining := by
  have h := (calculate_exact ..).mp a.read
  exact balances_at _ _ _ _ (read_sound _ _ _ _ _ _ h.read).1 (h.stable x mem).2

def joint (ds : I → Record Id P) (tie : I → I → Topic → Prop) :=
  let cs := fun i => updated (ds i)
  JointlyRealizable (simultaneous105 cs (links cs) (historiesFrom cs) tie)

theorem family (ds : I → Record Id P) (tie : I → I → Topic → Prop)
    (facts : consistentFacts (fun i => updated (ds i)) (fun _ => [])) :
    joint ds tie ↔ ∃ x, compatiblePicks (fun i => updated (ds i)) tie x :=
  (filings_exact _ tie facts).trans (choices_exact _ tie facts)

theorem single105 : joint (fun _ : Unit => a) (fun _ _ _ => True) := by
  apply (family (fun _ : Unit => a) (fun _ _ _ => True) ⟨fun _ _ _ => rfl,fun _ _ _ => ⟨rfl,rfl,rfl,rfl⟩⟩).mpr
  obtain ⟨x,h⟩ := nonempty_menu (updated a)
  exact ⟨fun _ => x,fun _ => h,fun _ _ _ _ => rfl⟩

end Obligations.Audit.BookFill.Sales.Timed
