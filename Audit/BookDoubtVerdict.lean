import Audit.BookDoubtRoute
namespace Obligations.Audit.BookDoubt
open IndependentGuarantee IndependentGuarantee.GuaranteeResponse
open Surety (Moment)
open BookAnnex (file doc Ground Cause reason cost)
open BookUnified (ledger105 burden)
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000

def expected (known : Option Moment) (proof : Option Bool) :=
  if decide (proof = some false) || known.any start.before then Verdict.unjustified
  else if known.isSome && proof == some true then .justified else .undetermined

def predicted (v : Verdict) : Route String String :=
  match v with
  | .justified => .suspended debt resume
  | .unjustified => .ordinary (.underReview debt)
  | .undetermined => .unresolvedHold debt

open Lean in
elab "plausibleImpl%" : term => do
  return mkConst (Name.num `_private.Obligations.GuaranteeResponse 0 ++
    `Obligations.IndependentGuarantee.GuaranteeResponse.plausible)
abbrev plausible := plausibleImpl%
def observed (known : Option Moment) (proof : Option Bool) :=
  plausible file (BookBank.terms ledger105) BookAnnex.packet start ⟨doubt,known,proof⟩

open IndependentGuarantee.Variation (File)
open IndependentGuarantee.Presentation (Filing)
private def inspectOne {Key Party : Type} [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (g : Terms Key Party) (raw : Filing Key Party)
    (start : Moment) (e : Evidence Key) : Except GuaranteeResponse.Issue Verdict := do
  if e.reasonable = some false || e.available.any start.before then return .unjustified
  match e.reason with
  | .other _ => return .unjustified
  | .eventAbsent key =>
    let some event ← (f.callEventFor raw start).mapError GuaranteeResponse.Issue.caseData | return .undetermined
    if key != event then return .unjustified
  | .invalidObligation id | .acceptedWithoutObjections id => if id != g.secured then return .unjustified
  | .unreliableAnnex n index =>
    let some packet := (raw.main :: raw.additions)[n]? | return .unjustified
    if !raw.related packet then return .unjustified
    match ← (packet.arrival (.atMoment start)).mapError GuaranteeResponse.Issue.delivery with
    | .waiting => return .unjustified
    | .unknown => return .undetermined
    | .atTime _ => pure ()
    if packet.annexes[index]?.isNone then return if packet.inventoryKnown then .unjustified else .undetermined
  if e.available.isNone then return .undetermined
  return if e.reasonable = some true then .justified else .undetermined


theorem grounds (known : Option Moment) (proof : Option Bool) :
    observed known proof = .ok (expected known proof) := by
  change inspectOne file (BookBank.terms ledger105) BookAnnex.packet start ⟨doubt,known,proof⟩ = _
  unfold inspectOne expected
  dsimp only
  cases known <;> cases proof with
  | none => first | rfl | (rename_i t; cases e : start.before t <;> simp only [Option.any,e] <;> rfl)
  | some b => cases b <;> first | rfl | (rename_i t; cases e : start.before t <;> simp only [Option.any,e] <;> rfl)

end Obligations.Audit.BookDoubt
