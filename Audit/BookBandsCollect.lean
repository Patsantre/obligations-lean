import Audit.BookBandsEvidence
namespace Obligations.Audit.BookBands
open Surety.Deadline

open Surety
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
  (t : Terms Id Party) (key : Id) (tr : Nat) (part : Component)
  (w : Window) (day : Nat) (cut : Option Moment) (xs : List (Submission Id Party))

abbrev Pair := MProd Evidence Evidence
def empty := evidence [] []

def admitted (f : Submission Id Party) :=
  f.debt = key && f.undertaking = t.id && f.claimant = t.creditor &&
  f.respondent = t.surety && f.tranche = tr && f.component = part &&
  t.effectiveFrom ≤ f.filedOn && f.filedOn ≤ day && t.activeOn f.filedOn

def step (f : Submission Id Party) (r : Pair) : _root_.Id (ForInStep Pair) :=
  if admitted t key tr part day f then
    let a := add r.snd f.portion (f.procedure.weight w f.filedOn day)
    match cut with
    | some m => pure (.yield ⟨add r.fst f.portion (atCut f m),a⟩)
    | none => pure (.yield ⟨r.fst,a⟩)
  else pure (.yield r)

def gather (r : Pair) := _root_.Id.run (forIn xs r (step t key tr part w day cut))
def complete (u : Band) := evidence [u] [u]
def limit (u : Band) (r : Pair) := if day ≤ w.last then complete u else r.snd
def scope (u : Band) (r : Pair) :=
  if cut.any (fun m => decide (m.day ≤ day)) then r.fst else complete u

def unionAt (u : Band) (r : Pair) (certain : Bool) :=
  intersections (bands certain (limit w day u r)) (bands certain (scope day cut u r))

theorem protection_impl (u : Band) :
    let r := gather t key tr part w day cut xs ⟨empty,empty⟩
    protection t key tr part u w day xs cut =
      Protected.fromBands u (unionAt w day cut u r true) (unionAt w day cut u r false) := by
  cases cut <;> rfl

end Obligations.Audit.BookBands
