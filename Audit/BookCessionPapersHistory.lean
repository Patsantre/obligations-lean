import Audit.BookCessionPapersOrigin
namespace Obligations.Audit.BookCessionPapers
open ClaimTransfer
open Surety (Moment)
open IndependentGuarantee.Presentation (CopyForm)
variable {K P I : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev Rows (K P I : Type) := List (Entry K (Posting K P I))
variable (c : Series K P I) (rows : Rows K P I) (t : Moment)
def revise : Series K P I := {c with base := {c.base with payments := rows}}

def target (k : K) :=
  (((NextTransfer.mk c.base.proposal none :: c.subsequent).filter (·.proposal.id == k)).filter
    (fun x => x.proposal.move.right = c.base.claim.id && !t.before x.proposal.move.effective)).head?

def agree (x : NextTransfer K P) :=
  rows.filter (fun r => r.time.before x.proposal.move.effective) =
    c.base.payments.filter (fun r => r.time.before x.proposal.move.effective)

theorem atTransfer (k : K) (same : ∀ x, target c t k = some x → agree c rows x) :
    (revise c rows).stageFor k t = c.stageFor k t := by
  unfold agree at same
  cases h : target c t k with
  | none => unfold target at h; simp only [Series.stageFor,revise,h]
  | some x =>
    have e := same x h
    unfold target at h
    simp only [Series.stageFor,revise,h]
    rw [e]

theorem papers (v : Inventory K P)
    (same : ∀ x, target c t v.deal = some x → agree c rows x) :
    v.outstanding (revise c rows) t = v.outstanding c t := by
  have e : (revise c rows).base.claim.id = c.base.claim.id := rfl
  simp only [Inventory.outstanding,e,atTransfer c rows t v.deal same]

end Obligations.Audit.BookCessionPapers
