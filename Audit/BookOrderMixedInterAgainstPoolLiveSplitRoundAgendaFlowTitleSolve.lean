import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitlePlan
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
variable (f : Flow.File P) (mode : AssignedSetoff.Reading) (ds : List (Instruction P))

def result (d c : Clock) : Option (Register P) := do
  let _ ← Flow.result f mode d c
  let u ← execute f.docket.batch mode d
  let schedule := script c f
  let l ← u.lines.find? (fun l => passive l.plan == schedule.target)
  let s ← atClose (closing f.docket) u l.plan.a
  let xs ← weave ds schedule.actions
  run ⟨l.plan.a,s⟩ f.evidence schedule.letters
    (init (initialState (closing f.docket) u l.plan.a s)) xs

def solve (r : Relation) :=
  result f mode ds (stamp (events f.docket.batch) r) (stamp (keys f) r)

def accepted (r : Relation) (w : Register P) :=
  let schedule := script (stamp (keys f) r) f
  Flow.resolves f mode r w.core ∧
  ∃ u, Live.resolves f.docket mode r u ∧
    ∃ l, u.lines.find? (fun l => passive l.plan == schedule.target) = some l ∧
    ∃ s, atClose (closing f.docket) u l.plan.a = some s ∧
    ∃ xs, weave ds schedule.actions = some xs ∧
      run ⟨l.plan.a,s⟩ f.evidence schedule.letters
        (init (initialState (closing f.docket) u l.plan.a s)) xs = some w

theorem solved {r : Relation} (hr : chronological r) (w : Register P) :
    solve f mode ds r = some w ↔ accepted f mode ds r w := by
  let a := script (stamp (keys f) r) f
  let d := stamp (events f.docket.batch) r
  constructor
  · intro h
    cases t : Flow.solve f mode r with
    | none => unfold Flow.solve at t; simp [solve,result,t] at h
    | some z =>
      have good := (exactSolve f mode hr z).mp t
      obtain ⟨_,_,u,g,l,found,_,_,_,s,hs,tr,_⟩ := good
      have ex : execute f.docket.batch mode d = some u := (execute_exact ..).mpr g.1
      unfold Flow.solve at t
      change u.lines.find? (fun l => passive l.plan == a.target) = some l at found
      change Trace _ _ a.letters _ a.actions z at tr
      unfold solve result at h
      simp only [t,bind,Option.bind,ex,found,hs] at h
      cases j : weave ds a.actions with
      | none => simp only [j,Option.bind] at h
      | some xs =>
        simp only [j,Option.bind] at h
        have old := projection _ _ _ _ _ _ h
        rw [woven _ _ _ j] at old
        have eq := Option.some.inj (((exactRun ..).mpr tr).symm.trans old)
        subst z
        exact ⟨(exactSolve f mode hr _).mp t,u,g,l,found,s,hs,xs,j,h⟩
  rintro ⟨q,u,g,l,found,s,hs,xs,j,h⟩
  have t := (exactSolve f mode hr _).mpr q
  have ex : execute f.docket.batch mode d = some u := (execute_exact ..).mpr g.1
  unfold Flow.solve at t
  simp only [solve,result,t,bind,Option.bind,ex,found,hs,j,h]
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
