import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowOrder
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
variable (f : Docket P) (v : Evidence) (x : Script P) (z : Live.Report P)

def initialState (t : Moment) (z : Live.Report P) (a : Case P) (s : Reading a.history.price) :
    State P := {book := beginAt t z a s}

def launch : Option (State P) := do
  let l ← z.lines.find? (fun l => passive l.plan == x.target)
  let a := l.plan.a
  let t := closing f
  if closeOne t z a && Split.ready a.history.price t [] && x.letters.all (fun n => t.before n.sent) then
    let s ← atClose t z a
    run ⟨a,s⟩ v x.letters (initialState t z a s) x.actions
  else none

def payments (w : State P) :=
  due w.debts + volume w.sent + w.retained = BatchPayments.sum Receipt.tender w.book.receipts

def replay (w : State P) :=
  ∃ l, z.lines.find? (fun l => passive l.plan == x.target) = some l ∧
    reconciled (closing f) z l.plan.a ∧ Split.ready l.plan.a.history.price (closing f) [] = true ∧
    (∀ n ∈ x.letters, (closing f).before n.sent = true) ∧
    ∃ s, atClose (closing f) z l.plan.a = some s ∧
      Trace ⟨l.plan.a,s⟩ v x.letters (initialState (closing f) z l.plan.a s) x.actions w ∧
      safe ⟨l.plan.a,s⟩ v (baseBook f.batch).records w ∧ payments w ∧
      principal w + Live.sum (passive l.plan) z + marked .cash s.stock + marked .identity s.stock =
        l.plan.a.history.price.chain.base.claim.quantity

theorem payment_balance {b : Base P} {rows : Rows P} (w : State P) (s : safe b v rows w) :
    payments w := by
  obtain ⟨⟨_,_,rs⟩,a,e,r,h,_⟩ := s
  unfold payments
  rw [h,r]
  exact allocated _ _ _ _ rs e

theorem start_safe {mode : AssignedSetoff.Reading} {r : Relation}
    (h : Live.resolves f mode r z) (a : Case P) (s : Reading a.history.price) (ok : Live.valid s) :
    safe ⟨a,s⟩ v (baseBook f.batch).records (initialState (closing f) z a s) :=
  ⟨⟨inherited a.history.price.chain.base.claim.creditor s ok,pairs h.1,by simp [initialState,beginAt]⟩,
    {},rfl,rfl,rfl,fun _ => rfl⟩

theorem launch_exact (w : State P) {mode : AssignedSetoff.Reading} {r : Relation}
    (h : Live.resolves f mode r z) : launch f v x z = some w ↔ replay f v x z w := by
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
        constructor
        · intro run'
          have tr := (exactRun ..).mp run'
          obtain ⟨y,ey,ok,_,eq⟩ := Live.outstanding _ _ _ pass.1
          cases Option.some.inj (ey.symm.trans g)
          obtain ⟨v',balance⟩ := invariant _ _ _ tr (start_safe f v z h _ _ ok)
          refine ⟨pass.1,pass.2.1,pass.2.2,tr,v',payment_balance v _ v',?_⟩
          rw [balance]
          change gross (beginAt (closing f) z l.plan.a s) + _ + _ + _ = _
          rw [opening _ _ _ _ ok]
          exact eq
        intro q
        exact (exactRun ..).mpr q.2.2.2.1
      rename_i fail
      simp only [Bool.and_eq_true,close_exact,List.all_eq_true,and_assoc] at fail
      exact iff_of_false (by simp) (fun h => fail ⟨h.1,h.2.1,h.2.2.1⟩)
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
