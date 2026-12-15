import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleDateNotice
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
theorem split_exact (w z : Inventory P) (s : Sale P) (h : split w s = some z) :
    let k := (s.deed.key,s.parent)
    let j := (s.deed.key,some s.deed.id)
    ∃ a, w k = some a ∧ w j = none ∧ k ≠ j ∧ s.deed.seller = a.holder ∧
      0 < s.deed.units ∧ s.deed.units ≤ a.units ∧
      z j = some ⟨s.deed.buyer,a.path ++ [s],s.deed.units⟩ ∧
      left z k + left z j = left w k ∧ ∀ i, i ≠ k → i ≠ j → z i = w i := by
  let k := (s.deed.key,s.parent)
  let j := (s.deed.key,some s.deed.id)
  cases e : w k with
  | none => simp [split,e,k] at h
  | some a =>
    cases t : w j with
    | some b => simp [split,e,t,k,j] at h
    | none =>
      have ne : k ≠ j := by intro eq; rw [eq,t] at e; contradiction
      simp only [split,bind,Option.bind,e,t] at h
      split at h
      · contradiction
      rename_i pass
      simp at pass
      cases Option.some.inj h
      refine ⟨a,e,t,ne,pass.1.1,?_,pass.2,?_,?_,?_⟩
      · have := pass.1.2; omega
      · simp [replaceAt]
      · simp only [left,replaceAt,if_neg ne,↓reduceIte,e,Option.map,Option.getD]
        omega
      intro i g l
      simp only [replaceAt,if_neg g,if_neg l]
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
