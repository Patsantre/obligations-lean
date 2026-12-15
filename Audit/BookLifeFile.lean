import Audit.BookDiagnosisPartial
import Audit.BookDischargeTests
namespace Obligations.Audit.BookLife
open Surety Surety.Change Surety.Deadline Surety.Lifecycle
open BookFill BookFill.ChargeTests BookChronology
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
abbrev History := Lawsuits String String
abbrev CaseLoan := Loan String String

structure Facts where
  amendment : Option Amendment := none
  succession : Succession String := .none
  refusals : List (Refusal String) := []
  duration : Duration := .absent
  acceleration : Option Acceleration := none

def firstDate : Date := ⟨1,1,1,by decide⟩
def issued := receive cappedOut 5 partialSale
def tranche (f : Facts) : Tranche :=
  { number := 1, initial := ⟨2100,0,.fixed firstDate⟩, change := f.amendment,
    acceleration := f.acceleration, interestThrough := 7 }

def normalize : RecoveryFile String String :=
  { issued.file with loan := {issued.file.loan with openedOn := firstDate.serial} }

def entry (s : Filing String String) : Submission String String :=
  let posted := postedInstallments issued.file.loan issued.file.journal
  let paid := Security.totalBy posted.payments (s.atTime.day - 1)
  ⟨s.debt,s.undertaking,s.claimant,s.respondent,1,.principal,⟨paid,paid+s.principalClaimed⟩,
    s.atTime.day,.ordinary s.route,some s.atTime.withinDay⟩

def file (f : Facts) (ys : History) : Except Problem CaseLoan := do
  let l ← fromFile normalize firstDate firstDate [tranche f]
  return {l with
    succession := f.succession, refusals := f.refusals, duration := f.duration,
    endEvent := .debtorLiquidated endDate, filings := ys.map entry}

inductive Status where
  | error (issue : Problem)
  | awaiting
  | ended
  | amount (value : Nat)
  | uncertain (confirmed extra : Nat)
  | shape
  deriving DecidableEq

def classify (o : Outcome String) : Status :=
  match o.standing with
  | .awaitingConsent => .awaiting
  | .ended => .ended
  | .continues =>
    let value := match o.onSurety with
      | none => some 0
      | some ⟨_,_,.perform n⟩ => some n
      | _ => none
    match value with
    | none => .shape
    | some n => if o.unresolved = 0 then .amount n else .uncertain n o.unresolved

def result (f : Facts) (ys : History) : Status :=
  match (file f ys).bind (fun l => l.claims 8) with
  | .error e => .error e
  | .ok o => classify o

def cap : Status → Option Nat
  | .amount n => some n
  | .ended => some 0
  | _ => none

def refusal (v : Nat) (ok : Bool := true) : Refusal String :=
  ⟨"П","К",4,4,.money v v,ok,none⟩

def change (face : Nat) (ok : Bool) : Amendment :=
  {effectiveOn := 3, revised := ⟨face,0,.fixed firstDate⟩,
   specific := if ok then some ⟨3,3⟩ else none}

def transfer (last consent : Nat) : Change.Transfer String :=
  {successor := "Н", effectiveOn := 3, notice := some ⟨4,max 4 last,by omega⟩,
   expressConsent := some ("Н",consent)}

end Obligations.Audit.BookLife
