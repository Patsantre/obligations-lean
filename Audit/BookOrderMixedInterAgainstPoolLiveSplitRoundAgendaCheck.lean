import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaOrder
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
variable (f : File P) (mode : AssignedSetoff.Reading)

def result (d c : Clock) : Option (Journal P) := do
  let z ← execute f.docket.batch mode d
  if valid f && ordered c (sort c f.actions) &&
      f.docket.batch.requests.all (fun q =>
        closeOne (closing f.docket) z (request f.docket.batch q mode d)) then
    launch f.docket (script c f) z
  else none

def resolves (r : Relation) (w : Journal P) :=
  let c := stamp (keys f) r
  valid f = true ∧ respects r (sort c f.actions) ∧
  ∃ z, Live.resolves f.docket mode r z ∧ Round.replay f.docket (script c f) z w ∧
    Round.settled f.docket (script c f) z w

def solve (r : Relation) := result f mode (stamp (events f.docket.batch) r) (stamp (keys f) r)

theorem exactSolve {r : Relation} (hr : chronological r) (w : Journal P) :
    solve f mode r = some w ↔ resolves f mode r w := by
  let d := stamp (events f.docket.batch) r
  let c := stamp (keys f) r
  have eq (z : Live.Report P) (h : execute f.docket.batch mode d = some z) :
      Live.resolves f.docket mode r z ↔
      (∀ q ∈ f.docket.batch.requests, reconciled (closing f.docket) z
        (request f.docket.batch q mode d)) := by
    exact ⟨fun g => g.2,fun g => ⟨(execute_exact ..).mp h,g⟩⟩
  constructor
  · intro h
    change result f mode d c = some w at h
    cases e : execute f.docket.batch mode d with
    | none => simp [result,e] at h
    | some z =>
      simp only [result,e,bind,Option.bind] at h
      split at h
      · rename_i pass
        simp only [Bool.and_eq_true,List.all_eq_true,close_exact] at pass
        have g := (eq z e).mpr pass.2
        exact ⟨pass.1.1,(order_exact f hr).mp pass.1.2,z,g,(launch_exact _ _ _ _ g).mp h,
          conservation _ _ _ _ g h⟩
      contradiction
  rintro ⟨v,o,z,g,t,_⟩
  have e : execute f.docket.batch mode d = some z := (execute_exact ..).mpr g.1
  have a := (order_exact f hr).mpr o
  have ok := (eq z e).mp g
  change result f mode d c = some w
  simp only [result,e,bind,Option.bind]
  split
  · exact (launch_exact _ _ _ _ g).mpr t
  rename_i bad
  exact False.elim (bad (by simp only [Bool.and_eq_true,List.all_eq_true,close_exact]; exact ⟨⟨v,a⟩,ok⟩))

def checkBook (test : Journal P → Bool) : Constraint := sparse {
  reads := comparisons (events f.docket.batch) ++ comparisons (keys f)
  run := fun r => (solve f mode r).any test
  stable := by
    intro a b same
    have old := localClock (events f.docket.batch) a b (fun e k => same e (List.mem_append_of_mem_left _ k))
    have new := localClock (keys f) a b (fun e k => same e (List.mem_append_of_mem_right _ k))
    simp only [solve,old,new] }

def supported (test : Journal P → Bool) (r : Relation) :=
  ∃ w, resolves f mode r w ∧ test w = true

theorem check_exact (test : Journal P → Bool) {r : Relation} (hr : chronological r) :
    (checkBook f mode test).run r = true ↔ supported f mode test r := by
  rw [checkBook,sparse_exact _ hr]
  simp only [supported,← exactSolve f mode hr]
  cases solve f mode r <;> simp [Option.any]

theorem unique {r : Relation} (hr : chronological r) {x y : Journal P}
    (h : resolves f mode r x) (g : resolves f mode r y) : x = y :=
  Option.some.inj (((exactSolve _ _ hr _).mpr h).symm.trans ((exactSolve _ _ hr _).mpr g))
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
