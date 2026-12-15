import Audit.BookOrderMixedInterChoices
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

structure Ticket (P : Type) where
  number : Nat
  payment : BatchTimeline.Event P

def point (p : Ticket P) := extra p.payment.stamp 1 p.number
def earlierThan (r : Relation) (p : Ticket P) (s : Stage P) := r (event s,point p)

def branch (e : Edge) (yes no : Constraint) : Constraint where
  reads := e :: (yes.reads ++ no.reads)
  run := fun r => if r e then yes.run r else no.run r
  stable := by
    intro g h eq
    dsimp only
    rw [eq e (.head _),yes.stable g h (fun x m => eq x (.tail _
      (List.mem_append_of_mem_left _ m))),no.stable g h (fun x m => eq x (.tail _
        (List.mem_append_of_mem_right _ m)))]

variable (p : Ticket P)
def before : Stages P → (Stages P → Constraint) → Constraint
  | [],k => k []
  | s :: ss,k =>
    if s.decision.before p.payment.stamp then before ss (fun ys => k (s :: ys))
    else branch (event s,point p) (before ss (fun ys => k (s :: ys))) (before ss k)

theorem before_exact {r : Relation} (hr : chronological r) (ss : Stages P) (k : Stages P → Constraint) :
    (before p ss k).run r = (k (ss.filter (earlierThan r p))).run r := by
  induction ss generalizing k with
  | nil => rfl
  | cons s ss ih =>
    rw [before,List.filter_cons]
    split
    · rename_i h
      have eq : earlierThan r p s = true := hr.2 (event s,point p) h
      simp only [eq,if_true,ih]
    simp only [branch,ih,earlierThan]
    split <;> rfl

def gate (ys : Stages P) : Constraint :=
  ⟨reads ys,fun r => precedes r ys,fun f g h => Bool.eq_iff_iff.mpr
    (order_local f g ys ys (original_order _) h)⟩

variable (b : Ledger P) (ns : Notices P)
def inspect (k : Setoff.Result P → Constraint) : Constraint :=
  let t := p.payment.stamp
  match noticeStages b ns t with
  | .error _ => constant false
  | .ok xs =>
    let zs := byDecision xs
    arrange zs.length zs (fun ys => both (gate ys) (before p ys (fun taken =>
      match replay b ns t taken with
      | .error _ => constant false
      | .ok out => k out)))

def partialRun (r : Relation) (out : Setoff.Result P) :=
  ∃ ys, trace b ns p.payment.stamp r ys ∧
    replay b ns p.payment.stamp (ys.filter (earlierThan r p)) = .ok out

theorem inspect_exact {r : Relation} (hr : chronological r) (k : Setoff.Result P → Constraint) :
    (inspect p b ns k).run r = true ↔ ∃ out, partialRun p b ns r out ∧ (k out).run r = true := by
  cases h : noticeStages b ns p.payment.stamp with
  | error => simp [inspect,h,constant,partialRun,trace]
  | ok xs =>
    simp only [inspect,h,arrange_exact r _ _ _ rfl,both,Bool.and_eq_true,before_exact p hr,gate]
    constructor
    · rintro ⟨ys,ord,clock,pass⟩
      cases eq : replay b ns p.payment.stamp (ys.filter (earlierThan r p)) with
      | error => simp [eq,constant] at pass
      | ok out => exact ⟨out,⟨ys,⟨xs,h,ord,clock⟩,eq⟩,by simpa only [eq] using pass⟩
    rintro ⟨out,⟨ys,⟨zs,read,ord,clock⟩,eq⟩,pass⟩
    rw [h] at read
    cases read
    exact ⟨ys,ord,clock,by simpa only [eq] using pass⟩

end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
