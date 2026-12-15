import Audit.BookFindingPost
namespace Obligations.Audit.BookFinding
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open IndependentGuarantee.Variation
open IndependentGuarantee.Presentation (Filing)
variable {Key Party : Type} [DecidableEq Key] [DecidableEq Party]

variable (f : IndependentGuarantee.Variation.File Key Party) (m : Recourse Key Party)
  (d : Dossier Key Party) (asOf : Moment)

abbrev TermsOf (Key Party : Type) := IndependentGuarantee.Terms Key Party

def evaluate (g : TermsOf Key Party) (raw : Filing Key Party) (fs : List Finding) :
    Except Issue (Award Party Key) := do
  let chosen ← actual fs asOf
  let causes ← traceOf (fun b => conduct f raw b chosen.knownAt) chosen.grounds
  post f m d asOf g chosen.payableAnyway causes

def precheck (next : TermsOf Key Party → Filing Key Party → Except Issue (Award Party Key)) :
    Except Issue (Award Party Key) := do
  let g ← f.originalTerms.mapError Issue.guarantee
  let .money _ := g.subject | throw .wrongCase
  if d.guarantee != g.id then throw .wrongCase
  let whenAt := d.versionSent.getD asOf
  if asOf.before whenAt then throw .conductUnproved
  let raw ← (f.caseData.filing g.id d.demand (some (.atMoment whenAt))).mapError (fun e => Issue.guarantee (.source e))
  if d.versionSent.any (· != raw.main.sent) then throw .wrongCase
  if d.versionSent.isNone then
    let history ← (f.caseData.correction g.id d.demand).mapError (fun e => Issue.guarantee (.source e))
    if history.any (fun h => h.earlier.any (fun r => r.version.main.sent.before raw.main.sent)) then throw .conductUnproved
  if raw.main.fromParty != d.respondent || raw.main.toParty != g.guarantor || raw.subject != g.subject then throw .wrongCase
  next g raw

theorem implementation (fs : List Finding) :
    assess f m {d with findings := fs} asOf =
      precheck f d asOf (fun g raw => evaluate f m d asOf g raw fs) := by rfl

end Obligations.Audit.BookFinding
