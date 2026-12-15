import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleDateReviewIssue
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
namespace Against
namespace Pool
namespace Live
open Subsidiary (Portion)
namespace Split
namespace Round
namespace Agenda
namespace Funds
namespace Flow
namespace Title
namespace Dated
namespace Review
variable (f : CaseFile P) (c : Clock)

def scan : Journal P → List (Row P) → Except Issue (Journal P)
  | w,[] => .ok w
  | w,x :: xs =>
    match step f c w x with
    | none => .error (reason f c w x)
    | some y => scan y xs

theorem scan_exact (w z : Journal P) (xs : List (Row P)) :
    scan f c w xs = .ok z ↔ run f c w xs = some z := by
  induction xs generalizing w with
  | nil => simp [scan,run]
  | cons x xs ih => cases e : step f c w x <;> simp [scan,run,e,ih]

theorem first_error (w : Journal P) (xs : List (Row P)) (e : Issue)
    (h : scan f c w xs = .error e) :
    ∃ left x right y, xs = left ++ x :: right ∧ run f c w left = some y ∧
      step f c y x = none ∧ reason f c y x = e := by
  induction xs generalizing w with
  | nil => contradiction
  | cons x xs ih =>
    cases t : step f c w x with
    | none =>
      simp [scan,t] at h
      exact ⟨[],x,xs,w,rfl,rfl,t,h⟩
    | some y =>
      simp [scan,t] at h
      obtain ⟨l,a,r,z,eq,g,q,u⟩ := ih y h
      exact ⟨x :: l,a,r,z,by simp [eq],by simp [run,t,g],q,u⟩

variable (mode : AssignedSetoff.Reading)
def diagnose (r : Relation) : Except Issue (Report P) :=
  let d := stamp (keys f) r
  let xs := sort d (rows f)
  if !checkInput f then .error .input
  else if !ordered d xs then .error .calendar
  else match scan f d {} xs with
    | .error e => .error e
    | .ok w => match settle f mode w r with
      | none => .error .unresolved
      | some u => .ok u

theorem exact_result (r : Relation) (u : Report P) :
    diagnose f mode r = .ok u ↔ solve f mode r = some u := by
  let d := stamp (keys f) r
  let xs := sort d (rows f)
  cases v : checkInput f with
  | false => simp [diagnose,solve,prepare,v]
  | true =>
    cases o : ordered d xs with
    | false => simp [diagnose,solve,prepare,v,o,d,xs]
    | true =>
      cases t : run f d {} xs with
      | none =>
        cases g : scan f d {} xs with
        | error e => simp [diagnose,solve,prepare,v,o,t,g,d,xs]
        | ok w => have eq := (scan_exact ..).mp g; rw [t] at eq; contradiction
      | some w =>
        have g := (scan_exact ..).mpr t
        cases e : settle f mode w r <;> simp [diagnose,solve,prepare,v,o,t,g,d,xs,e]

theorem notice_conflict (r : Relation) (id : String) (h : diagnose f mode r = .error (.notice id)) :
    let d := stamp (keys f) r
    ∃ l i x t w, sort d (rows f) = l ++ .act (i,.send x) :: t ∧
      run f d {} l = some w ∧ step f d w (.act (i,.send x)) = none ∧ x.id = id ∧ conflict f d w i x := by
  unfold diagnose at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i e g
    cases h
    obtain ⟨l,a,t,w,eq,ok,bad,whyBad⟩ := first_error _ _ _ _ _ g
    cases a with
    | sale => cases whyBad
    | act a =>
      obtain ⟨i,x⟩ := a
      cases x with
      | ordinary => cases whyBad
      | send x => exact ⟨l,i,x,t,w,eq,ok,bad,(notice_exact ..).mp whyBad⟩
  split at h <;> cases h
end Review
end Dated
end Title
end Flow
end Funds
end Agenda
end Round
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
