import Audit.BookTraceLoanReplayGap
import Audit.BookBandsLinkedRange
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace OriginTrace
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192


namespace Capital
open Surety.Deadline Surety.Lifecycle

namespace Linked
open BookBands Surety Surety.Change
open Lean in
elab "principalBandImpl%" : term => do
  let n := Name.num `_private.Obligations.SuretyLifecycle 0 ++ `Obligations.Surety.Lifecycle.Loan.principalBand
  return mkConst n

variable (l : Loan String Party) (day : Nat) (m : Moment) (b : Tranche)
  (f : Submission String Party)

def balance := principalBandImpl% l b
  (reading b.initial b.change (min day m.day) (min day m.day)) day

def terms := {l.terms with effectiveFrom := max l.signed.serial l.terms.effectiveFrom}
def period := b.windowAt l.calendar l.signed l.duration (min day m.day)

def portion (certain : Bool) :=
  share (terms l) l.key b.number .principal (period l day m b) day m l.filings
    (balance l day m b) certain f

def detailedPart :=
  protection (terms l) l.key b.number .principal (balance l day m b) (period l day m b)
    day l.filings (some m)

theorem low (active : m.day ≤ day) (mem : f ∈ l.filings) :
    portion l day m b f true ≤ (detailedPart l day m b).confirmed :=
  maximum_bound _ _ _ _ _ _ _ _ _ _ active mem

theorem high (active : m.day ≤ day) :
    upper (detailedPart l day m b) ≤ cost (fun g => portion l day m b g false) l.filings :=
  sum_bound _ _ _ _ _ _ _ _ _ active

def line : Lawsuits String Party :=
  if f.tranche ≠ b.number ∨ f.component ≠ .principal then [] else
  match f.procedure, f.withinDay with
  | .ordinary route, some order =>
    [⟨f.debt,f.undertaking,f.claimant,f.respondent,⟨f.filedOn,order⟩,route,portion l day m b f false⟩]
  | _,_ => []

def tranche := l.filings.bind (line l day m b)

def project (x : Replay.Record Party) : Lawsuits String Party :=
  match x.loan.endEvent with
  | .debtorLiquidated cut => x.loan.tranches.bind (tranche x.loan x.date cut)
  | _ => []

def brief (f : Desk.Form Party Bank) (c : Contract) :=
  ((Replay.capture c f).map project).getD []

end Linked

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
