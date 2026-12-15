import Audit.BookIncomingTests
namespace Obligations.Audit.BookDebtForm
open DebtAssumption BookIncoming
open Surety (Moment)
open ClaimTransfer.Formality (FileFacts Reference Medium Level Instrument)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def a := deal ⟨false,false,false⟩ none
def signed : Moment := ⟨2,0⟩
def cut : Moment := ⟨9,0⟩
def doc (f : FileFacts Nat Nat) : FileFacts Nat Nat :=
  {f with source := 1,agreed := signed,publicity := .ordinary}
def caseFile (f : FileFacts Nat Nat) : Facts Nat Nat :=
  {direct a signed cut (some ⟨3,0⟩) with form := some {ref := a.ref, facts := doc f}}

def distinct {P : Type} [DecidableEq P] (ps : List P) (x y : P) :=
  x != y && ps.contains x && ps.contains y
def opponents := distinct a.participants
def matchesRef (r : Reference Nat Nat) := r.identifies 1 3 2 6 7

def gate (f : FileFacts Nat Nat) : Except Problem (Option ClaimTransfer.FormBarrier) := do
  let check := do
    let report ← f.reviewTransaction 1 matchesRef opponents cut
    pure report.status
  let status ← check.mapError Problem.form
  status.barrier.mapError Problem.form

def decision (f : FileFacts Nat Nat) : Except Problem Decision := do
  if let some barrier ← gate f then return ⟨.form barrier,.originalOnly,some signed,none,false⟩
  return ⟨.transferred,.replacement,some signed,some ⟨3,0⟩,false⟩

theorem same (f : FileFacts Nat Nat) :
    a.decide (caseFile f) cut cut = decision (doc f) := by
  have eq : f.instruments.filter (fun _ => true) = f.instruments := by
    induction f.instruments with
    | nil => rfl
    | cons x xs ih => simp [List.filter,ih]
  change decision {doc f with instruments := f.instruments.filter (fun _ => true)} = decision (doc f)
  rw [eq]
  rfl

def proposal : ClaimTransfer.Proposal Nat Nat :=
  {id := 3, move := ⟨2,5,6,7,signed⟩,route := .agreement true true}

def opposed {P : Type} [DecidableEq P] (p q x y : P) :=
  (x == p && y == q) || (x == q && y == p)

theorem sides : opponents = opposed 6 7 := by
  funext x y
  change distinct [6,7] x y = opposed 6 7 x y
  simp [distinct,opposed,List.contains,List.elem]
  apply Bool.eq_iff_iff.mpr
  repeat' split
  all_goals simp_all <;> omega

theorem cession (f : FileFacts Nat Nat) :
    (doc f).reviewTransaction 1 matchesRef opponents cut =
      (doc f).review 1 proposal cut := by
  rw [sides]
  rfl

def viaCession (f : FileFacts Nat Nat) : Except Problem Decision := do
  let review ← ((doc f).review 1 proposal cut).mapError Problem.form
  let block ← review.status.barrier.mapError Problem.form
  match block with
  | none => return ⟨.transferred,.replacement,some signed,some ⟨3,0⟩,false⟩
  | some why => return ⟨.form why,.originalOnly,some signed,none,false⟩

theorem referral (f : FileFacts Nat Nat) :
    a.decide (caseFile f) cut cut = viaCession f := by
  rw [same]
  unfold decision gate viaCession
  rw [cession]
  cases (doc f).review 1 proposal cut with
  | error => rfl
  | ok r => cases r with
    | mk x y z u => cases z <;> rfl

end Obligations.Audit.BookDebtForm
