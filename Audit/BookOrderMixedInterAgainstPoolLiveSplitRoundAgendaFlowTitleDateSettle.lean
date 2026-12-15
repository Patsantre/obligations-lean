import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleDatePost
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
def filtered (f : CaseFile P) (w : Journal P) :=
  {f.base with actions := f.base.actions.filter (fun x => w.retained.contains x.1)}

def amountAt (w : Journal P) (k : Key P) :=
  BatchPayments.sum (fun i => if i.1 = k then left w.stock i else 0) w.parts

def postedAt (w : Journal P) (k : Key P) (value : Posting P → Nat) :=
  BatchPayments.sum (fun p => if paymentKey p.request = k then value p else 0) w.posted

def matchesBook (w : Journal P) (z : Register P) (p : Posting P) :=
  let k := paymentKey p.request
  amountAt w k == claimsFor k z.core.debts &&
  postedAt w k paid == paidFor k z.core.sent &&
  (z.core.book.page.record.seen.contains p.request.id == p.credited)

def sendIds (xs : List (Flow.Item P)) := xs.filterMap fun x => match x.2 with
  | .send t => some t.id
  | _ => none

def checkInput (f : CaseFile P) :=
  unique f && distinct (sendIds f.base.actions) &&
  f.orders.all (fun o => f.base.actions.any fun x => match x.2 with
    | .send t => t.id == o.id && refundable (paymentKey t)
    | _ => false)

def prepare (f : CaseFile P) (c : Clock) : Option (Journal P) :=
  let xs := sort c (rows f)
  if checkInput f && ordered c xs then run f c {} xs else none

structure Report (P : Type) where
  journal : Journal P
  register : Register P

def settle (f : CaseFile P) (mode : AssignedSetoff.Reading) (w : Journal P)
    (r : Relation) : Option (Report P) := do
  let g := filtered f w
  if (Flow.sort (stamp (Flow.keys g) r) g.actions).map Prod.fst != w.retained.reverse then none else
    let z ← Title.solve g mode w.plan.reverse r
    if w.posted.all (matchesBook w z) then some ⟨w,z⟩ else none

def solve (f : CaseFile P) (mode : AssignedSetoff.Reading) (r : Relation) :=
  (prepare f (stamp (keys f) r)).bind (fun w => settle f mode w r)

def accepted (f : CaseFile P) (mode : AssignedSetoff.Reading) (r : Relation) (u : Report P) :=
  let c := stamp (keys f) r
  let w := u.journal
  let g := filtered f w
  checkInput f = true ∧ respects r (sort c (rows f)) ∧ run f c {} (sort c (rows f)) = some w ∧
  (Flow.sort (stamp (Flow.keys g) r) g.actions).map Prod.fst = w.retained.reverse ∧
  Title.accepted g mode w.plan.reverse r u.register ∧
  ∀ p ∈ w.posted, matchesBook w u.register p = true

theorem solved (f : CaseFile P) (mode : AssignedSetoff.Reading) {r : Relation}
    (hr : chronological r) (u : Report P) :
    solve f mode r = some u ↔ accepted f mode r u := by
  obtain ⟨w,z⟩ := u
  let c := stamp (keys f) r
  have eq := exactOrder f hr
  simp only [accepted,← Title.solved _ _ _ hr,← eq]
  constructor
  · intro h
    unfold solve prepare at h
    dsimp only at h
    split at h
    · rename_i ok
      cases t : run f c {} (sort c (rows f)) with
      | none => simp only [t,Option.bind] at h
      | some y =>
        simp only [t,Option.bind,settle,bind] at h
        split at h
        · contradiction
        rename_i same
        cases e : Title.solve (filtered f y) mode y.plan.reverse r with
        | none => simp only [e,Option.bind] at h
        | some a =>
          simp only [e,Option.bind] at h
          split at h
          · rename_i all
            simp at h
            obtain ⟨rfl,rfl⟩ := h
            simp at same
            exact ⟨(Bool.and_eq_true ..|>.mp ok).1,(Bool.and_eq_true ..|>.mp ok).2,rfl,same,e,
              List.all_eq_true.mp all⟩
          contradiction
    contradiction
  rintro ⟨ok,o,t,s,e,all⟩
  simp [solve,prepare,ok,o,t,settle,s,e,List.all_eq_true.mpr all]
  exact all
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
