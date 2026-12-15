import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleDateAudit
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
def physical (p : Posting P) : Funds.Transfer P := {p.request with recipient := p.order.actual}

def passThrough (p : Posting P) : Due P :=
  ⟨p.request.id,.turnover,p.order.actual,p.part.holder,onward p⟩

def cashAt (w : Journal P) (k : Key P) :=
  (w.posted.filter (fun p => decide (paymentKey p.request = k))).map physical

def owedAt (w : Journal P) (k : Key P) :=
  (w.posted.filter (fun p => decide (paymentKey p.request = k))).map passThrough

theorem physical_exact (w : Journal P) (k : Key P) :
    volume (cashAt w k) = postedAt w k tender ∧ due (owedAt w k) = postedAt w k onward := by
  simp only [volume,cashAt,due,owedAt,postedAt]
  induction w.posted with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    by_cases h : paymentKey p.request = k
    · simp [List.filter,h,BatchPayments.sum,physical,passThrough,tender,ih]
    simp [List.filter,h,BatchPayments.sum,ih]

theorem cash_exact (f : CaseFile P) (mode : AssignedSetoff.Reading) {r : Relation}
    (hr : chronological r) (u : Report P) (h : solve f mode r = some u) (p : Posting P)
    (m : p ∈ u.journal.posted) :
    let k := paymentKey p.request
    physical p ∈ cashAt u.journal k ∧ passThrough p ∈ owedAt u.journal k ∧
    amountAt u.journal k + volume (cashAt u.journal k) =
      originAmount k (original k) u.register + postedAt u.journal k mistaken ∧
    due (owedAt u.journal k) ≤ postedAt u.journal k paid ∧
    (p.credited = false → (passThrough p).units = 0 ∧ mistaken p = tender p) ∧
    (0 < (passThrough p).units → (physical p).recipient ≠ p.part.holder ∧ p.credited = true) := by
  have q := (certificate f mode hr u ((solved f mode hr u).mp h)).2 p m
  have a := physical_exact u.journal (paymentKey p.request)
  dsimp only
  rw [a.1,a.2]
  have e : p ∈ u.journal.posted.filter (fun b => decide (paymentKey b.request = paymentKey p.request)) :=
    List.mem_filter.mpr ⟨m,by simp⟩
  refine ⟨List.mem_map_of_mem physical e,List.mem_map_of_mem passThrough e,q.2.2.2.1,q.2.2.2.2,?_,?_⟩
  · intro no
    have le := onward_le p
    simp [paid,no] at le
    simp [passThrough,le,mistaken,no]
  intro pos
  change 0 < onward p at pos
  constructor
  · intro eq
    change p.order.actual = p.part.holder at eq
    simp [onward,eq] at pos
  have g := Nat.lt_of_lt_of_le pos (onward_le p)
  cases e : p.credited <;> simp [paid,e] at g ⊢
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
