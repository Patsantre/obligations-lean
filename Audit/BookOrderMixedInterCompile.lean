import Audit.BookOrderMixedInterProjection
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

def filterLines (s : Stage P) : Lines P → (Lines P → Constraint) → Constraint
  | [],k => k []
  | z :: zs,k =>
    if z.1.payment.stamp.before s.decision then filterLines s zs (fun rest => k (z :: rest))
    else if s.decision.before z.1.payment.stamp then filterLines s zs k
    else branch (point z.1,event s) (filterLines s zs (fun rest => k (z :: rest))) (filterLines s zs k)

theorem filtered {r : Relation} (hr : chronological r) (s : Stage P) (ps : Lines P)
    (k : Lines P → Constraint) :
    (filterLines s ps k).run r = (k (visible r s ps)).run r := by
  induction ps generalizing k with
  | nil => rfl
  | cons z zs ih =>
    rw [filterLines,visible,List.filter_cons]
    split
    · rename_i h
      rw [if_pos (hr.2 (point z.1,event s) h),ih]
      rfl
    split
    · rename_i h
      have off := reverse hr.1 _ _ (hr.2 (event s,point z.1) h)
      simp [off,ih,visible]
    simp only [branch,ih,visible]
    split <;> rfl

variable {root : Ledger P} {stamp : Moment}
def program (ps : Lines P) (k : Working root stamp → Constraint) :
    Stages P → Working root stamp → Constraint
  | [],w => k w
  | s :: ss,w => filterLines s ps (fun zs =>
    match applyStage s zs w with
    | .error _ => constant false
    | .ok u => program ps k ss u)

theorem program_exact {r : Relation} (hr : chronological r) (ps : Lines P)
    (k : Working root stamp → Constraint) (ss : Stages P) (w : Working root stamp) :
    (program ps k ss w).run r = true ↔ ∃ z, chain r ps ss w = .ok z ∧ (k z).run r = true := by
  induction ss generalizing w with
  | nil => simp [program,chain]
  | cons s ss ih =>
    rw [program,filtered hr,chain]
    cases applyStage s (visible r s ps) w <;> simp [Except.bind,constant,ih]

variable (b : Ledger P) (ns : Notices P) (t : Moment)
def takeAt (r : Relation) (stop : Option (Ticket P)) (ys : Stages P) :=
  match stop with
  | none => ys
  | some p => ys.filter (earlierThan r p)
def untilAt (stop : Option (Ticket P)) (ys : Stages P) (k : Stages P → Constraint) :=
  match stop with
  | none => k ys
  | some p => before p ys k

def readAtCut (ps : Lines P) (stop : Option (Ticket P)) (k : Setoff.Result P → Constraint) : Constraint :=
  match noticeStages b ns t with
  | .error _ => constant false
  | .ok xs =>
    let zs := byDecision xs
    arrange zs.length zs (fun ys => both (gate ys) (untilAt stop ys fun ss =>
      program ps (fun w => k (finish ps w)) ss (init b ns t)))

def account (ps : Lines P) (stop : Option (Ticket P)) (r : Relation) (out : Setoff.Result P) :=
  ∃ ys, trace b ns t r ys ∧ compute b ns t r ps (takeAt r stop ys) = .ok out

theorem read_exact {r : Relation} (hr : chronological r) (ps : Lines P) (stop : Option (Ticket P))
    (k : Setoff.Result P → Constraint) :
    (readAtCut b ns t ps stop k).run r = true ↔
      ∃ out, account b ns t ps stop r out ∧ (k out).run r = true := by
  have eq (ys : Stages P) (f : Stages P → Constraint) :
      (untilAt stop ys f).run r = (f (takeAt r stop ys)).run r := by
    cases stop with
    | none => rfl
    | some p => exact before_exact p hr ys f
  cases h : noticeStages b ns t with
  | error => simp [readAtCut,h,account,trace,constant]
  | ok xs =>
    simp only [readAtCut,h,arrange_exact r _ _ _ rfl,both,Bool.and_eq_true,gate,eq,program_exact hr]
    constructor
    · rintro ⟨ys,ord,clock,w,run,ok⟩
      exact ⟨_,⟨ys,⟨xs,h,ord,clock⟩,by rw [compute,run]; rfl⟩,ok⟩
    rintro ⟨out,⟨ys,⟨zs,read,ord,clock⟩,run⟩,ok⟩
    rw [h] at read
    cases read
    refine ⟨ys,ord,clock,?_⟩
    unfold compute at run
    cases e : chain r ps (takeAt r stop ys) (init b ns t) with
    | error => simp [e,Except.map] at run
    | ok w =>
      simp only [e,Except.map,Except.ok.injEq] at run
      exact ⟨w,rfl,by rw [run]; exact ok⟩

end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
