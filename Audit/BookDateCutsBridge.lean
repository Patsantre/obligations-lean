import Audit.BookDateCutsFile
namespace Obligations.Audit.BookDateCuts
open ClaimTransfer ClaimTransfer.Future ClaimTransfer.Formality
open BookAssetCuts BookPaperCuts BookAssentCuts
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {K P I : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]
abbrev Problem := Sum Future.Problem Formality.Problem
def applyForm (f : FileFacts K P) (contract : K) (asOf : Moment)
    (c : Series K P I) : Except Formality.Problem (Series K P I) := do
  match c.subsequent with
  | [] => return c
  | [link] =>
    if link.proposal.move.effective.before f.agreed then throw .chronology
    if f.publicity = .specialRule then throw .specialLaw
    let review ← f.review contract link.proposal asOf
    let barrier ← review.status.barrier
    let p := {link.proposal with formBarrier := barrier}
    return {c with subsequent := [{link with proposal := p}]}
  | _ => throw .source

def compose (f : FileFacts K P) (d : Deal K P I) (r : Right K P I)
    (prior : File K P I) (reg : Register K) (cut asOf : Moment)
    (limits : Restrictions K P := {}) : Except Problem (Future.Stage × Series K P I) := do
  if f.agreed != d.agreed || f.source != r.contract then throw (.inr .source)
  let (stage,c) ← (d.afterPurchase r prior reg cut asOf limits).mapError Sum.inl
  let result ← (applyForm f r.contract asOf c).mapError Sum.inr
  return (stage,result)

theorem preserved (f : FileFacts K P) (contract : K) (asOf : Moment)
    (c out : Series K P I) (h : applyForm f contract asOf c = .ok out) :
    out.base = c.base ∧ out.immediateLinks = c.immediateLinks ∧
    out.subsequent.map (fun x => (x.proposal.id,x.proposal.move,x.terms)) =
      c.subsequent.map (fun x => (x.proposal.id,x.proposal.move,x.terms)) := by
  unfold applyForm at h
  simp only [bind,Except.bind,pure,Except.pure] at h
  repeat' first | split at h | contradiction
  all_goals cases h <;> simp_all

theorem unchanged (f : FileFacts K P) (contract : K) (asOf : Moment)
    (c : Series K P I) (link : NextTransfer K P) (v : Formality.Review)
    (one : c.subsequent = [link]) (whenOk : link.proposal.move.effective.before f.agreed = false)
    (usual : f.publicity = .ordinary) (read : f.review contract link.proposal asOf = .ok v)
    (ok : v.status.barrier = .ok link.proposal.formBarrier) :
    applyForm f contract asOf c = .ok c := by
  cases c
  simp only at one
  subst_vars
  simp [applyForm,whenOk,usual,read,ok,bind,Except.bind,pure,Except.pure]

theorem separate (f : FileFacts K P) (d : Deal K P I) (r : Right K P I)
    (prior : File K P I) (reg : Register K) (cut asOf : Moment) (limits : Restrictions K P)
    (es : List (RegistryEntry K P)) :
    compose {f with entries := es} d r prior reg cut asOf limits =
      compose f d r prior reg cut asOf limits := rfl

end Obligations.Audit.BookDateCuts
