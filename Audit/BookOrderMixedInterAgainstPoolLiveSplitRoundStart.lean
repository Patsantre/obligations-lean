import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundRun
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
structure Script (P : Type) where
  target : Target P
  actions : List (Event P)
  letters : List (Letter P) := []

def beginAt (t : Moment) (z : Live.Report P) (a : Case P) (s : Reading a.history.price) : Journal P :=
  ⟨⟨initial t z a s,z.final.core,[]⟩,[],[]⟩

variable (f : Docket P) (x : Script P) (z : Live.Report P)
def launch : Option (Journal P) := do
  let l ← z.lines.find? (fun l => passive l.plan == x.target)
  let a := l.plan.a
  let t := closing f
  if closeOne t z a && ready a.history.price t [] && x.letters.all (fun n => t.before n.sent) then
    let s ← atClose t z a
    run ⟨a,s⟩ x.letters (beginAt t z a s) x.actions
  else none

def replay (w : Journal P) :=
  ∃ l, z.lines.find? (fun l => passive l.plan == x.target) = some l ∧
    reconciled (closing f) z l.plan.a ∧ ready l.plan.a.history.price (closing f) [] = true ∧
    (∀ n ∈ x.letters, (closing f).before n.sent = true) ∧
    ∃ s, atClose (closing f) z l.plan.a = some s ∧
      run ⟨l.plan.a,s⟩ x.letters (beginAt (closing f) z l.plan.a s) x.actions = some w ∧
      safe ⟨l.plan.a,s⟩ (baseBook f.batch).records w

theorem launch_exact (w : Journal P) {mode : AssignedSetoff.Reading} {r : Relation}
    (h : resolves f mode r z) : launch f x z = some w ↔ replay f x z w := by
  cases e : z.lines.find? (fun l => passive l.plan == x.target) with
  | none => simp [launch,replay,e]
  | some l =>
    cases g : atClose (closing f) z l.plan.a with
    | none => simp [launch,replay,e,g]
    | some s =>
      simp [launch,replay,e,g,close_exact,List.all_eq_true,and_assoc]
      split
      · rename_i pass
        simp [close_exact,List.all_eq_true,and_assoc] at pass
        simp only [pass.1,pass.2.1,pass.2.2,true_and,iff_self_and]
        refine ⟨fun run' => ⟨pass.2.2,run',?_⟩,fun h => h.2.1⟩
        have v := replay_valid _ _ _ _ ((evaluate_exact ..).mp g)
        exact invariant _ x.letters (beginAt (closing f) z l.plan.a s) w x.actions ⟨inherited l.plan.a.history.price.chain.base.claim.creditor s v,pairs h.1,by simp [beginAt]⟩ run'
      rename_i fail
      simp only [Bool.and_eq_true,close_exact,List.all_eq_true,and_assoc] at fail
      exact iff_of_false (by simp) (fun h => fail ⟨h.1,h.2.1,h.2.2.1⟩)
end Round
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
