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
variable (ns : Notices P) (seen : Moment) (b : Ledger P) (xs : Queue P)

variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)
local notation "F" => fits ds policy vs edge rules
local notation "K" => keyOf vs (reference ∘ vs)
local notation "T" => proposed ds policy

def admitted (r : Relation) :=
  (∃ y, responds b ns seen r y) ∧
  ∀ p ∈ xs, ∃ y, responds b ns p.payment.stamp r y

theorem accountAllowed {t : Moment} {ps : Lines P} {stop : Option (Ticket P)}
    {r : Relation} {out : Setoff.Result P} (ok : account b ns t ps stop r out) :
    ∃ y, responds b ns t r y := by
  obtain ⟨ys,m,_⟩ := ok
  exact ⟨_,.inr ⟨ys,m,rfl⟩⟩

theorem allowed {r : Relation} {ps lines : Lines P} {out : Setoff.Result P}
    (m : Route ns seen b r ps xs lines out) : admitted ns seen b xs r := by
  induction m with
  | finish h => exact ⟨accountAllowed _ _ h,by simp⟩
  | post pick _ paid _ ih =>
    refine ⟨ih.1,?_⟩
    intro p mem
    rcases (removed pick p).mp mem with rfl|k
    · obtain ⟨_,h,_⟩ := paid
      exact accountAllowed _ _ h
    exact ih.2 p k

def timeAllowed (t : Moment) : Constraint :=
  match noticeStages b ns t with
  | .error _ => constant true
  | .ok zs => examine (byDecision zs) (fun _ => true)

theorem timeAllowed_exact (t : Moment) (r : Relation) :
    (timeAllowed ns b t).run r = true ↔ ∃ y, responds b ns t r y := by
  have eq : (timeAllowed ns b t).run r = (check b ns t (fun _ => true)).run r := by
    cases e : noticeStages b ns t <;> simp [timeAllowed,check,e,constant]
  simp [eq,check_exact]

def everyTime : Queue P → Constraint
  | [] => timeAllowed ns b seen
  | p :: qs => both (timeAllowed ns b p.payment.stamp) (everyTime qs)

theorem every_exact (r : Relation) :
    (everyTime ns seen b xs).run r = true ↔ admitted ns seen b xs r := by
  induction xs with
  | nil => simp [everyTime,admitted,timeAllowed_exact]
  | cons p qs ih =>
    simp only [everyTime,both,Bool.and_eq_true,timeAllowed_exact,ih,admitted,List.forall_mem_cons]
    exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩

def neg (c : Constraint) : Constraint :=
  ⟨c.reads,fun r => !(c.run r),fun g u h => congrArg Bool.not (c.stable g u h)⟩

def violation (test : Test P) :=
  sparse (both (everyTime ns seen b xs) (neg (run ns seen b xs.length [] xs test)))

theorem violation_exact {r : Relation} (hr : chronological r) (test : Test P) :
    (violation ns seen b xs test).run r = true ↔
      admitted ns seen b xs r ∧ ¬ ∃ lines out, Route ns seen b r [] xs lines out ∧
        test lines out = true := by
  rw [violation,sparse_exact _ hr]
  simp only [both,neg,Bool.and_eq_true,every_exact,Bool.not_eq_true',← Bool.not_eq_true,
    run_exact _ _ _ hr _ _ _ _ rfl]

end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
