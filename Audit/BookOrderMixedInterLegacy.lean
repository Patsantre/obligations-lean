import Audit.BookOrderMixedInterSound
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

variable {root : Ledger P} {stamp : Moment}
theorem fixedBase (w : Working root stamp) : rebase w root rfl = w := by
  obtain ⟨⟨t,book,ms⟩,paired,ctx,date⟩ := w
  change t = stamp at date
  change book = {root with records := book.records} at ctx
  subst t
  cases book
  cases root
  simp only [Discharge.Book.mk.injEq] at ctx
  rcases ctx with ⟨rfl,_,rfl,rfl,rfl⟩
  rfl

theorem plain (s : Stage P) (w : Working root stamp) :
    applyStage s [] w = s.post w stamp := by
  have off : documented root s [] = false := by simp [documented]
  change (s.postWithOrder (documented root s []) (rebase w root rfl) stamp).map
    (fun z => rebase z root rfl) = _
  rw [fixedBase,off,Stage.post]
  cases s.postWithOrder false w stamp <;> simp [Except.map,fixedBase]

variable (b : Ledger P) (ns : Notices P) (t : Moment)
theorem unchanged (r : Relation) (ys : Stages P) :
    compute b ns t r [] ys = replay b ns t ys := by
  have identity (go : Runner (base b ns t) t)
      (nil : ∀ w, go [] w = .ok w)
      (cons : ∀ x xs w, go (x :: xs) w = (x.post w t).bind (go xs))
      (xs : Stages P) (w : Working (base b ns t) t) :
      chain r [] xs w = go xs w := by
    induction xs generalizing w with
    | nil => exact (nil w).symm
    | cons s ss ih =>
      rw [chain,cons]
      change (applyStage s [] w).bind _ = _
      rw [plain]
      exact congrArg (Except.bind (s.post w t)) (funext ih)
  have read (go : Runner (base b ns t) t)
      (nil : ∀ w, go [] w = .ok w)
      (cons : ∀ x xs w, go (x :: xs) w = (x.post w t).bind (go xs)) :
      compute b ns t r [] ys = (go ys (init b ns t)).map
        (fun v => {v.toResult with entries := v.entries.reverse}) := by
    rw [compute,identity go nil cons]
    congr 1
    funext v
    change { (rebase v (base b ns t) rfl).toResult with entries := v.entries.reverse } = _
    rw [fixedBase]
  unfold replay stageOrderRead
  exact read _ (fun _ => rfl) (fun _ _ _ => rfl)

theorem noPayments (r : Relation) (out : Setoff.Result P) :
    account b ns t [] none r out ↔ Certified b ns t r out := by
  rw [← certified]
  simp [account,takeAt,unchanged,responds]

theorem beforePayment (p : Ticket P) (r : Relation) (out : Setoff.Result P) :
    account b ns p.payment.stamp [] (some p) r out ↔ partialRun p b ns r out := by
  simp [account,takeAt,unchanged,partialRun]


theorem guard (s : Stage P) (ps : Lines P) (ok : documented b s ps = true) :
    (∃ z ∈ ps, z.1.payment.stamp = s.decision) ∧
    ∀ d ∈ b.duties, d.target = s.notice.active.target ∨ d.target = s.notice.passive.target →
      ∀ x ∈ d.case.schedule.paid, x.when = s.decision → x.amount = 0 := by
  simp only [documented,clearAt,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    beq_iff_eq] at ok
  refine ⟨ok.2,?_⟩
  intro d m linked x k eq
  have h := ok.1 d m
  rw [if_pos (by simpa using linked)] at h
  simpa [eq] using List.all_eq_true.mp h x k

end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
