import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleDateReviewSource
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
structure Result (P : Type) where
  book : Report P
  opening : Allocation P
  account : Account P

variable (f : CaseFile P) (mode : AssignedSetoff.Reading) (b : Basis) (xs : List (Item P))

def gate (u : Report P) :=
  Titles.Former.fresh Prod.fst xs && distinct (u.journal.posted.map fun p => p.request.id) &&
    u.journal.posted.all (fun p => decide (originTag p ∈ Dated.keys f))

def finish (c : Clock) (u : Report P) : Except Issue (Result P) :=
  if gate f xs u then
    match allocate b u.journal.posted with
    | .error e => .error e
    | .ok a => match run c u (start a) (sort c xs) with
      | .error e => .error e
      | .ok z => .ok ⟨u,a,z⟩
  else .error .input

def evaluate (r : Relation) : Except Issue (Result P) :=
  match diagnose f mode r with
  | .error e => .error e
  | .ok u => finish f b xs (stamp (keys f xs) r) u

def resolved (r : Relation) (z : Result P) :=
  let c := stamp (keys f xs) r
  accepted f mode r z.book ∧ gate f xs z.book = true ∧
  allocate b z.book.journal.posted = .ok z.opening ∧
  run c z.book (start z.opening) (sort c xs) = .ok z.account

theorem exact_finish (c : Clock) (u : Report P) (z : Result P) :
    finish f b xs c u = .ok z ↔ u = z.book ∧ gate f xs u = true ∧
      allocate b u.journal.posted = .ok z.opening ∧
      run c u (start z.opening) (sort c xs) = .ok z.account := by
  obtain ⟨v,a,y⟩ := z
  constructor
  · intro h
    unfold finish at h
    split at h
    · rename_i ok
      split at h
      · contradiction
      rename_i d g
      split at h
      · contradiction
      rename_i q t
      cases h
      exact ⟨rfl,ok,g,t⟩
    contradiction
  rintro ⟨rfl,k,g,t⟩
  simp only [finish,k,↓reduceIte,g,t]

theorem exact_eval {r : Relation} (hr : chronological r) (z : Result P) :
    evaluate f mode b xs r = .ok z ↔ resolved f mode b xs r z := by
  simp only [evaluate,resolved,← solved f mode hr,← exact_result]
  cases h : diagnose f mode r with
  | error e => simp
  | ok u =>
    simp only [exact_finish]
    constructor <;> rintro ⟨q,g,a,t⟩
    · subst u; exact ⟨rfl,g,a,t⟩
    cases Except.ok.inj q
    exact ⟨rfl,g,a,t⟩

theorem unique_result {r : Relation} (hr : chronological r) (z y : Result P)
    (h : resolved f mode b xs r z) (g : resolved f mode b xs r y) : z = y :=
  Except.ok.inj (((exact_eval _ _ _ _ hr _).mpr h).symm.trans ((exact_eval _ _ _ _ hr _).mpr g))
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
