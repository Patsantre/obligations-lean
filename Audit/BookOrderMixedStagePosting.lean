import Audit.BookOrderMixedStageOrder
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

variable (b : Discharge.Book String P) (ns : List (Setoff.Notice P)) (seen : Moment)
def replay (ys : Stages P) := stageOrderRead b ns seen id ys

theorem posted (ys : Stages P) (out : Setoff.Result P) (h : replay b ns seen ys = .ok out) :
    out.asOf = seen ∧ out.PairedToSource b ns ∧
    out.book = {b.throughDate seen with records := out.book.records} := by
  let base := (sourceBook b (ns.eraseDups.map (·.id))).throughDate seen
  have work (z : Except (Damages.Issue String) (Working base seen))
      (eq : z.map (fun v => {v.toResult with entries := v.entries.reverse}) = .ok out) :
      out.asOf = seen ∧ out.PairedToSource b ns ∧
      out.book = {b.throughDate seen with records := out.book.records} := by
    cases z with
    | error err => contradiction
    | ok w =>
      simp only [Except.map,Except.ok.injEq] at eq
      subst out
      refine ⟨w.dated,?_,w.context⟩
      simp only [Result.PairedToSource,List.reverse_reverse]
      exact w.paired
  unfold replay stageOrderRead at h
  exact work _ h

theorem balanced (ys : Stages P) (out : Setoff.Result P) (h : replay b ns seen ys = .ok out)
    (doc : String) :
    SetoffPostingConsistency.volume doc out.book.records =
      SetoffPostingConsistency.volume doc (sourceBook b (ns.eraseDups.map (·.id))).records +
        2 * out.applied doc := by
  have u := SetoffPostingConsistency.paired_volume doc (posted b ns seen ys out h).2.1
  rw [List.reverse_reverse] at u
  exact u

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
