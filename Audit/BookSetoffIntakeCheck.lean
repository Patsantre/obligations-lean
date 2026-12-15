import Audit.BookSetoffProofGap
import Audit.BookIntakeTotal
import Audit.BookIntakeBankTests
namespace Obligations.Audit.BookSetoffIntake
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]

deriving instance DecidableEq for Delay.Schedule
deriving instance DecidableEq for Delay.Case
deriving instance DecidableEq for Discharge.Duty
deriving instance DecidableEq for Discharge.Book
deriving instance DecidableEq for Setoff.Result
deriving instance DecidableEq for AssignedSetoff.Basis
deriving instance DecidableEq for AssignedSetoff.Result

structure Evidence (P T : Type) where
  price : ClaimTransfer.Denominated P T
  basis : Basis P
  awareness : List (ClaimTransfer.Defences.Awareness String P)
  early : EarlyScope

def replay (f : Finale P) (e : Evidence P T) :=
  assessOn e.price f.book e.basis f.notice .sarbash2016 e.awareness e.early

inductive Fault where
  | undelivered | future | issue (why : Issue) | absent | mismatch
  deriving DecidableEq

def inspect (f : Finale P) (e : Evidence P T) : Option Fault := do
  let some cut := f.notice.delivered | return .undelivered
  if f.date.before cut then return .future
  match replay f e with
  | .error why => return .issue why
  | .ok none => return .absent
  | .ok (some out) => if out = f.assignment then none else some .mismatch

def authentic (f : Finale P) (e : Evidence P T) :=
  (∃ cut, f.notice.delivered = some cut ∧ f.date.before cut = false) ∧
  replay f e = .ok (some f.assignment)

theorem exact_check (f : Finale P) (e : Evidence P T) :
    inspect f e = none ↔ authentic f e := by
  cases d : f.notice.delivered with
  | none => simp [inspect,authentic,d]
  | some t =>
    cases h : f.date.before t <;> simp [inspect,authentic,d,h]
    cases k : replay f e with
    | error => simp
    | ok o => cases o <;> simp

end Obligations.Audit.BookSetoffIntake
