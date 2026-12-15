import Audit.BookCessionPapersHistory
namespace Obligations.Audit.BookCessionPapers
open ClaimTransfer
open Surety (Moment)
open IndependentGuarantee.Presentation (CopyForm)
variable {K P I : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable (c : Series K P I) (rows : Rows K P I) (t : Moment)
def unchanged := ∀ xs : List (NextTransfer K P), c.movesThrough t = .ok xs →
  ∀ x, xs.getLast? = some x → agree c rows x

theorem lastStage (same : unchanged c rows t) :
    (revise c rows).lastMoveState t = c.lastMoveState t := by
  have fixed : (revise c rows).movesThrough t = c.movesThrough t := rfl
  unfold Series.lastMoveState
  rw [fixed]
  cases h : c.movesThrough t with
  | error => rfl
  | ok xs =>
    simp only [bind,Except.bind]
    cases j : xs.getLast? with
    | none => rfl
    | some x =>
      have e := same xs h x j
      unfold agree at e
      simp only [revise]
      rw [e]

theorem recipient (same : unchanged c rows t) :
    (revise c rows).adviceAt t = c.adviceAt t := by
  unfold Series.adviceAt Series.possibleAdviceAt
  rw [lastStage c rows t same]
  rfl

theorem combined (v : Inventory K P) (s : Stage K P) (a : Advice K P)
    (right : v.right = c.base.claim.id) (hit : c.stageFor v.deal t = .ok (some s))
    (passed : s.finding.passes = true) (sale : s.proposal.route = .agreement true true)
    (clear : ((needs v).map Requirement.material).eraseDups.length = (needs v).length)
    (letter : c.adviceAt t = .ok a)
    (first : ∀ x, target c t v.deal = some x → agree c rows x)
    (last : unchanged c rows t) :
    (revise c rows).adviceAt t = .ok a ∧
    (revise c rows).stageFor v.deal t = .ok (some s) ∧
    ∀ extra : List (Handover K P),
      let w := {v with handed := v.handed ++ extra}
      w.outstanding (revise c rows) t =
        .ok ((((needs v).filter (missing v s t)).filter
          (fun n => !extra.any (fun r => r.fulfils s.proposal s.proposal.move.fromParty n t))).map (duty s)) := by
  refine ⟨(recipient c rows t last).trans letter,(atTransfer c rows t _ first).trans hit,?_⟩
  intro extra w
  rw [papers c rows t w first,balance w c s t right hit passed sale clear]
  have app (xs ys : List (Handover K P)) (f : Handover K P → Bool) :
      (xs ++ ys).any f = (xs.any f || ys.any f) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.any,ih,Bool.or_assoc]
  have ff (xs : List (Requirement K)) (p q : Requirement K → Bool) :
      (xs.filter p).filter q = xs.filter (fun n => p n && q n) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases h : p x <;> cases j : q x <;> simp [List.filter,h,j,ih]
  unfold missing
  simp [w,needs,app,ff,Bool.not_or]

end Obligations.Audit.BookCessionPapers
