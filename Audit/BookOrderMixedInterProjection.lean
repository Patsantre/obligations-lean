import Audit.BookOrderMixedInterJoint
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
namespace TimedReplay
variable (b : Ledger P) (ns : Notices P) (t : Moment)
def base := (sourceBook b (ns.eraseDups.map (·.id))).throughDate t

theorem recordsPaid (book : Ledger P) (ps : Lines P) :
    (ledger book ps).records = book.records := by
  induction ps generalizing book with
  | nil => rfl
  | cons z _ ih => exact ih (write book z.1.payment z.2)

variable {root : Ledger P} {stamp : Moment}
def rebase (w : Working root stamp) (book : Ledger P) (same : book.records = root.records) :
    Working book stamp :=
  ⟨⟨stamp,{book with records := w.book.records},w.entries⟩,by rw [same]; exact w.paired,rfl,rfl⟩

def clearAt (book : Ledger P) (s : Stage P) :=
  book.duties.all fun duty =>
    if duty.target == s.notice.active.target || duty.target == s.notice.passive.target then
      duty.case.schedule.paid.all fun x => x.when != s.decision || x.amount == 0
    else true

def documented (book : Ledger P) (s : Stage P) (ps : Lines P) :=
  clearAt book s && ps.any fun z => z.1.payment.stamp == s.decision

def applyStage (s : Stage P) (ps : Lines P) (w : Working root stamp) :
    Except (Damages.Issue String) (Working root stamp) :=
  let v := rebase w (ledger root ps) (recordsPaid root ps)
  (s.postWithOrder (documented root s ps) v stamp).map fun z =>
    rebase z root (recordsPaid root ps).symm

def visible (r : Relation) (s : Stage P) (ps : Lines P) :=
  ps.filter (fun z => r (point z.1,event s))

def chain (r : Relation) (ps : Lines P) : Stages P → Working root stamp →
    Except (Damages.Issue String) (Working root stamp)
  | [],w => .ok w
  | s :: ss,w => (applyStage s (visible r s ps) w).bind (chain r ps ss)

def init : Working (base b ns t) t := ⟨⟨t,base b ns t,[]⟩,.initial,rfl,rfl⟩
def finish (ps : Lines P) (w : Working root stamp) :=
  let v := rebase w (ledger root ps) (recordsPaid root ps)
  {v.toResult with entries := v.entries.reverse}
def compute (r : Relation) (ps : Lines P) (ys : Stages P) :=
  (chain r ps ys (init b ns t)).map (finish ps)

theorem oneStage (s : Stage P) (ps : Lines P) (w u : Working root stamp)
    (ok : applyStage s ps w = .ok u) (m : Setoff.Match) (hit : m ∈ u.entries) :
    m ∈ w.entries ∨ reflects s m ∧ s.permitted ≠ none := by
  let v := rebase w (ledger root ps) (recordsPaid root ps)
  let flag := documented root s ps
  change (s.postWithOrder flag v stamp).map _ = _ at ok
  cases h : s.postWithOrder flag v stamp with
  | error => simp [h,Except.map] at ok
  | ok z =>
    simp only [h,Except.map,Except.ok.injEq] at ok
    subst u
    change m ∈ z.entries at hit
    by_cases bad : s.permitted = none
    · have eq := unknown_sameOrdered stamp flag s v z bad h
      rw [← eq] at hit
      exact .inl hit
    exact (delta stamp (BatchDelta.postOrdered stamp s flag v z h) m hit).imp id (fun e => ⟨e,bad⟩)

end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
