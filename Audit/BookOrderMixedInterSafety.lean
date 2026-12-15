import Audit.BookOrderMixedInterCut
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

namespace Interleave
open BatchTimeline (Ledger Notices write)
open BatchPayments (Answer)

variable (p : Ticket P) (b : Ledger P) (ns : Notices P)
local notation "t" => p.payment.stamp
theorem single {r : Relation} (hr : chronological r) {x y : Setoff.Result P}
    (a : partialRun p b ns r x) (c : partialRun p b ns r y) : x = y := by
  obtain ⟨ys,⟨xs,h,o,g⟩,run⟩ := a
  obtain ⟨zs,⟨ws,k,d,l⟩,other⟩ := c
  rw [h] at k
  cases k
  rw [oneOrder hr o d (Bool.and_eq_true _ _ |>.mp g).1 (Bool.and_eq_true _ _ |>.mp l).1] at run
  exact Except.ok.inj (run.symm.trans other)

theorem earlyEntries {r : Relation} {out : Setoff.Result P} (ok : partialRun p b ns r out) :
    out.asOf = t ∧ out.PairedToSource b ns ∧
    (∀ doc, SetoffPostingConsistency.volume doc out.book.records =
      SetoffPostingConsistency.volume doc (sourceBook b (ns.eraseDups.map (·.id))).records +
        2 * out.applied doc) ∧
    ∀ m ∈ out.entries, r (decision m.declaration m.decision m.effective,point p) = true ∧
      ∃ s, reflects s m ∧ s.notice ∈ ns ∧ s.notice.permitted t = some true ∧
        (t).before m.effective = false ∧ SetoffStages.Bounds s ∧
        ∃ d, s.notice.delivered = some d ∧ (t).before d = false ∧
          r (delivery m.declaration d,decision m.declaration m.decision m.effective) = true ∧
          m.decision = (if m.effective.before d then d else m.effective) := by
  obtain ⟨ys,⟨xs,h,ord,g⟩,run⟩ := ok
  have post := posted b ns t _ out run
  refine ⟨post.1,post.2.1,balanced b ns t _ out run,?_⟩
  intro m hit
  obtain ⟨s,a,tag,known⟩ := matched t b ns _ out run m hit
  obtain ⟨mem,early⟩ := List.mem_filter.mp a
  obtain ⟨src,time,bounds,d,del,eq⟩ := sourced b ns t h ord s mem
  obtain ⟨permit,notFalse,u,release,when⟩ := screenedAll t b ns xs h s
    (SetoffStages.source xs s ((order_mem ord s).mpr mem))
  have same := Option.some.inj (del.symm.trans release)
  subst u
  refine ⟨?_,s,tag,src,?_,by rw [tag.2.1]; exact time,bounds,d,del,when,?_,?_⟩
  · rw [tag.1,tag.2.1,tag.2.2.1]; exact early
  · rw [← permit]
    cases q : s.permitted with
    | none => contradiction
    | some v => cases v <;> first | contradiction | rfl
  · have edge := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp g).2 s mem
    rw [tag.1,tag.2.1,tag.2.2.1]
    simpa [issued,event,del] using edge
  rw [tag.2.1,tag.2.2.1,eq]

theorem completeAt {r : Relation} {out : Setoff.Result P}
    (all : ∀ ys, trace b ns t r ys → ∀ s ∈ ys, earlierThan r p s = true) :
    partialRun p b ns r out ↔ Certified b ns t r out := by
  have eq (ys) (m : trace b ns t r ys) : ys.filter (earlierThan r p) = ys := by
    have e := all ys m
    clear m
    induction ys with
    | nil => rfl
    | cons s ys ih =>
      rw [List.filter_cons,if_pos (e _ (.head _)),ih (fun x k => e x (.tail _ k))]
  rw [← certified]
  constructor
  · rintro ⟨ys,m,k⟩
    rw [eq ys m] at k
    exact .inr ⟨ys,m,k⟩
  rintro (⟨_,_,bad⟩|⟨ys,m,k⟩)
  · contradiction
  exact ⟨ys,m,by rw [eq ys m]; exact k⟩

end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
