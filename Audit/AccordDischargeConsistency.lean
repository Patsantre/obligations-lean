import Obligations.Accord
import Obligations.Consistency

namespace Obligations.Audit.AccordDischargeConsistency
open Accord Discharge Consistency
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)

private def t (n : Nat) : Moment := ⟨n,0⟩
private def yes := Evidence.decided true (t 0)
private def principal : Duty Nat Nat :=
  ⟨{schedule := ⟨⟨1,2,3,4,5,t 1⟩,t 0,3,[⟨t 1,3⟩],[],t 6⟩},true⟩
private def book : Book Nat Nat := {duties := [principal]}

inductive Reading where | sarbash | deferred
inductive Stage where | beforeReceipt | receipt

private def terms (r : Reading) (partialCover : Bool) : Agreement Nat Nat := {
  id := 6, debt := principal.target, substitute := 7, different := by decide
  signed := match r with | .sarbash => t 4 | .deferred => t 2
  period := .agreed (t 4), debtorAssented := yes, creditorAssented := yes
  lawful := yes, consistentWithNature := yes
  coverage := if partialCover then .named [⟨principal.target,.part ⟨1,3⟩,none⟩] else .wholeFamily }

private def receipt : Transfer Nat Nat := {
  fromParty := 4, toParty := 5, item := 7, offered := t 4, tendered := .decided true (t 4)
  conforms := .decided true (t 4), received := some (t 4,.decided true (t 4)) }

private def cut : Stage → Moment | .beforeReceipt => t 3 | .receipt => t 4

private def common (r : Reading) (part : Bool) (s : Stage) := do
  let snapshot ← (terms r part).bookAt book (some receipt) (cut s) (t 6)
  snapshot.remaining principal.target (cut s) (t 6)

private def original (r : Reading) (part : Bool) (s : Stage) :=
  (terms r part).original book (some receipt) principal.target (cut s) (t 6)

private def balance (part : Bool) : Stage → Nat
  | .beforeReceipt => 3
  | .receipt => if part then 1 else 0

private def demandable (r : Reading) (part : Bool) (s : Stage) :=
  match r,s with | .deferred,.beforeReceipt => balance part .receipt | _,_ => balance part s

theorem same_book (r : Reading) (part : Bool) (s : Stage) :
    common r part s = .ok (balance part s) ∧ original r part s =
      .ok ⟨balance part s,⟨demandable r part s,demandable r part s⟩⟩ := by
  cases r <;> cases part <;> cases s <;> exact ⟨rfl,rfl⟩

inductive Finding where
  | common (n : Nat)
  | original (v : OriginalPosition)

def model : Model Bool Reading Unit Stage Finding (Stage → OriginalPosition) where
  admissible a := a.cut = t 4 ∧ a.knownThrough = t 6
  possible a o := ∀ s, o s = ⟨balance a.history s,⟨demandable a.reading a.history s,
    demandable a.reading a.history s⟩⟩
  derives a _ s f := match f with
    | .common n => common a.reading a.history s = .ok n
    | .original v => original a.reading a.history s = .ok v
  satisfies o s f := match f with
    | .common n => n = (o s).remaining
    | .original v => v = o s
  gap _ _ := False

theorem accord_realizable : JointlyRealizable model := by
  intro a _
  refine ⟨_,fun _ => rfl,?_⟩
  intro _ s f law
  obtain ⟨g,sp⟩ := same_book a.reading a.history s
  cases f with
  | common n => exact Except.ok.inj (law.symm.trans g)
  | original v => exact Except.ok.inj (law.symm.trans sp)

end Obligations.Audit.AccordDischargeConsistency
