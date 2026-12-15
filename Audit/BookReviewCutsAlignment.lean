import Audit.BookReviewCutsFile
namespace Obligations.Audit.BookReviewCuts
open IndependentGuarantee IndependentGuarantee.Presentation IndependentGuarantee.Examination
open Surety (Moment)
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false

open BookExamination
variable {K P : Type} [DecidableEq K] [DecidableEq P]
abbrev contents := examImpl% Bundle.filing
abbrev uncertainContents := examImpl% Bundle.uncertainContents

def normalized (f : Variation.File K P) (g : Terms K P) (id : K)
    (raw : Filing K P) (b : BundleValue K P) :=
  let replace := fun (r : Filing K P) =>
    if r.main.guarantee = g.id && r.main.demand = id && r.main.sent = raw.main.sent then contents b else r
  let histories := f.caseData.corrections.map fun h =>
    let rounds := h.earlier.map fun round => {round with version := replace round.version}
    {h with earlier := rounds}
  {f with caseData := {f.caseData with
    filings := f.caseData.filings.map (fun (records : List (Filing K P)) => records.map replace),corrections := histories}}

variable (f : Variation.File K P) (id : K) (t : Moment) (g : Terms K P)
  (raw : Filing K P) (b : BundleValue K P) (events : List (Examination.Entry K P))
  (r : Report K P)

def aligned :=
  (normalized f g id raw b).claimFiling id t = .ok r.outstanding ∧
  (normalized f g id raw b).filingStatus id t = .ok r.documentary

theorem recover {A : Type} (z : Except Variation.Error A) (v : A)
    (h : z.mapError Examination.Issue.caseData = .ok v) : z = .ok v := by
  cases z <;> simp_all [Except.mapError]

theorem alignedReport (sel : selectFiling f id t = .ok raw)
    (terms : f.originalTerms = .ok g) (ok : bundle raw t = .ok b)
    (result : examine f id events t = .ok (some r)) :
    aligned f id t g raw b r := by
  unfold selectFiling at sel
  unfold bundle at ok
  unfold aligned normalized
  unfold contents
  simp only [examine,sel,terms,ok,Except.mapError,bind,Except.bind,pure,Except.pure,
    throw,MonadExceptOf.throw] at result
  repeat' first | contradiction | split at result
  all_goals simp only [Except.ok.injEq,Option.some.injEq] at result
  all_goals
    subst r
    constructor <;> apply recover <;> assumption

end Obligations.Audit.BookReviewCuts
