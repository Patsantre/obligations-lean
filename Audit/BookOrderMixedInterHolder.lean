import Audit.BookOrderMixedInterAll
import Audit.BookOrderCompactPostingIdentitySuccessionPathInterval
import Audit.BookOrderCompactPostingIdentitySuccessionAvailable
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
namespace Titles
open Obligations.Audit.FiniteConsistency.History.Posting.IdentityCheck
open Succession
def priorList {X : Type} (key : X → Event) (e : Event) : List X → (List X → Constraint) → Constraint
  | [],k => k []
  | x :: xs,k =>
    if (key x).1.before e.1 then priorList key e xs (fun rest => k (x :: rest))
    else if e.1.before (key x).1 then priorList key e xs k
    else branch (key x,e) (priorList key e xs (fun rest => k (x :: rest))) (priorList key e xs k)

def prefixOf {X : Type} (r : Relation) (key : X → Event) (e : Event) (xs : List X) :=
  xs.filter (fun x => r (key x,e))

theorem priorList_exact {X : Type} {r : Relation} (hr : chronological r) (key : X → Event)
    (e : Event) (ps : List X) (k : List X → Constraint) :
    (priorList key e ps k).run r = (k (prefixOf r key e ps)).run r := by
  induction ps generalizing k with
  | nil => rfl
  | cons z zs ih =>
    rw [priorList,prefixOf,List.filter_cons]
    split
    · rename_i h
      rw [if_pos (hr.2 (key z,e) h),ih]
      rfl
    split
    · rename_i h
      have off := reverse hr.1 _ _ (hr.2 (e,key z) h)
      simp [off,ih,prefixOf]
    simp only [branch,ih,prefixOf]
    split <;> rfl


def paymentKey (z : Ticket P × Answer) := point z.1
variable (b : Ledger P) (ns : Notices P) (e : Event) (ls : Lines P)
def snapshot (k : Setoff.Result P → Constraint) : Constraint :=
  match noticeStages b ns e.1 with
  | .error _ => constant false
  | .ok xs =>
    let zs := byDecision xs
    arrange zs.length zs (fun ys => both (gate ys) (priorList event e ys fun ss =>
      priorList paymentKey e ls fun ps => program ps (fun w => k (finish ps w)) ss (init b ns e.1)))

def balance (r : Relation) (out : Setoff.Result P) :=
  ∃ ys, trace b ns e.1 r ys ∧ compute b ns e.1 r (prefixOf r paymentKey e ls) (prefixOf r event e ys) = .ok out

theorem snapshot_exact {r : Relation} (hr : chronological r) (k : Setoff.Result P → Constraint) :
    (snapshot b ns e ls k).run r = true ↔ ∃ out, balance b ns e ls r out ∧ (k out).run r = true := by
  cases h : noticeStages b ns e.1 with
  | error => simp [snapshot,h,balance,trace,constant]
  | ok xs =>
    simp only [snapshot,h,arrange_exact r _ _ _ rfl,both,Bool.and_eq_true,gate,priorList_exact hr,program_exact hr]
    constructor
    · rintro ⟨ys,ord,clock,w,run,ok⟩
      exact ⟨_,⟨ys,⟨xs,h,ord,clock⟩,by rw [compute,run]; rfl⟩,ok⟩
    rintro ⟨out,⟨ys,⟨zs,read,ord,clock⟩,run⟩,ok⟩
    rw [h] at read
    cases read
    refine ⟨ys,ord,clock,?_⟩
    unfold compute at run
    cases he : chain r (prefixOf r paymentKey e ls) (prefixOf r event e ys) (init b ns e.1) with
    | error => simp [he,Except.map] at run
    | ok w =>
      simp only [he,Except.map,Except.ok.injEq] at run
      exact ⟨w,rfl,by rw [run]; exact ok⟩


theorem uniqueBalance {b : Ledger P} {ns : Notices P} {atKey : Event} {ps : Lines P}
     {r : Relation} (hr : chronological r) {x y : Setoff.Result P}
    (a : balance b ns atKey ps r x) (c : balance b ns atKey ps r y) : x = y := by
  obtain ⟨ys,⟨xs,h,o,g⟩,run⟩ := a
  obtain ⟨zs,⟨ws,k,d,l⟩,other⟩ := c
  rw [h] at k
  cases k
  rw [oneOrder hr o d (Bool.and_eq_true _ _ |>.mp g).1 (Bool.and_eq_true _ _ |>.mp l).1] at run
  exact Except.ok.inj (run.symm.trans other)


end Titles
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
