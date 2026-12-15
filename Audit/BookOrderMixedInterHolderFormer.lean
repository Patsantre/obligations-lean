import Audit.BookOrderMixedInterHolderUniversal
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

namespace Interleave
open BatchTimeline (Ledger Notices write)
open BatchPayments (Answer)
namespace TimedReplay
namespace Titles
open Obligations.Audit.FiniteConsistency.History.Posting.IdentityCheck
open Succession
namespace Former
abbrev Letter (P : Type) := ClaimTransfer.Notice String P
abbrev Proof (P : Type) := ClaimTransfer.TransferProof String P
structure Sale (P : Type) where
  source : Card P
  proposal : ClaimTransfer.Proposal String P
  part : Subsidiary.Portion
  id : Nat
  terms : ClaimTransfer.Terms := {}
  character : ClaimTransfer.Character := .ordinary
  letters : List (Nat × Letter P) := []
  proofs : List (Nat × Proof P) := []

variable (s : Sale P)
def deed := Path.Deed.assign s.source.target.contract s.proposal s.terms s.part
def chainFile : Path.File P := ⟨s.source,s.character,[deed s]⟩
def transfer := mark (fun _ => s.id) (deed s)
def arrival (id : Nat) (t : Moment) := extra t 3 id
def confirmation (id : Nat) (t : Moment) := extra t 4 id
def returnDate (id : Nat) (t : Moment) := extra t 5 id
def proofKey (x : Nat × Proof P) := extra x.2.received 6 x.1

def earlier (x y : Event) (yes no : Constraint) :=
  if x.1.before y.1 then yes else if y.1.before x.1 then no else branch (x,y) yes no

theorem earlier_exact {r : Relation} (hr : chronological r) (x y : Event) (yes no : Constraint) :
    (earlier x y yes no).run r = if r (x,y) then yes.run r else no.run r := by
  unfold earlier
  split
  · rename_i h; rw [if_pos (hr.2 (x,y) h)]
  split
  · rename_i h; simp [reverse hr.1 _ _ (hr.2 (y,x) h)]
  simp only [branch]

variable (e : Event)
def observe (key : Moment → Event) (t : Option Moment) (k : Option Moment → Constraint) :=
  match t with
  | none => k none
  | some d => earlier (key d) e (k (some d)) (k none)

def known (r : Relation) (key : Moment → Event) (t : Option Moment) :=
  t.filter (fun d => r (key d,e))

theorem observe_exact {r : Relation} (hr : chronological r) (key : Moment → Event)
    (t : Option Moment) (k : Option Moment → Constraint) :
    (observe e key t k).run r = (k (known e r key t)).run r := by
  cases t with
  | none => rfl
  | some d => simp only [observe,earlier_exact hr,known,Option.filter]; split <;> rfl

def delivered (x : Nat × Letter P) : Option Event :=
  match x.2.delivery with
  | .received t | .deemed t => some (arrival x.1 t)
  | _ => none

def present (r : Relation) (x : Nat × Letter P) : Option (Letter P) :=
  if (delivered x).all (fun a => r (a,e)) then
    some {x.2 with confirmed := known e r (confirmation x.1) x.2.confirmed,mayPayOldAgain := known e r (returnDate x.1) x.2.mayPayOldAgain}
  else none

def letterAt (x : Nat × Letter P) (k : Option (Letter P) → Constraint) :=
  let yes := observe e (confirmation x.1) x.2.confirmed fun c =>
    observe e (returnDate x.1) x.2.mayPayOldAgain fun m =>
      k (some {x.2 with confirmed := c,mayPayOldAgain := m})
  match delivered x with
  | none => yes
  | some a => earlier a e yes (k none)

theorem letter_exact {r : Relation} (hr : chronological r) (x : Nat × Letter P)
    (k : Option (Letter P) → Constraint) :
    (letterAt e x k).run r = (k (present e r x)).run r := by
  cases h : delivered x with
  | none => simp [letterAt,h,observe_exact e hr,present]
  | some a => cases ha : r (a,e) <;> simp [letterAt,h,earlier_exact hr,ha,observe_exact e hr,present]
end Former
end Titles
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
