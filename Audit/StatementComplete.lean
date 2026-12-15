import Audit.RenderChecks

namespace Obligations.Audit.StatementComplete
open AssignedExecution AssignedCoverage AssignedSlices
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (a : AssignedBar.Input P I) (o : AssignedSetoff.Result P)
variable (date : AssignedBar.delivered a) (run : AssignedBar.produced a o)

/-- После получения результата на дату доставки штатная выписка всегда
доступна. В пустом журнале достаточно проверить исходные записи цены. -/
theorem available : ∃ s, AssignedSlices.read a o = .ok s := by
  by_cases empty : o.ledger.entries = []
  · obtain ⟨d,⟨g,snap⟩,_⟩ := ((AssignedExecution.exact a o date).mpr run).2
    exact (StatementReady.iffSnapshot a o date run empty d ⟨_,snap⟩).mpr
      (RenderChecks.snapshot a.history.price a.cut g d snap)
  exact StatementReady.active a o date run empty

theorem statement : ∃ s, AssignedSlices.read a o = .ok s ∧
    CoveredStatement.report a o = some s ∧ priceRead a o = .ok s.total ∧
    s.before = 0 ∧ s.holder = o.holderRemaining ∧ s.retained = o.retained ∧
    s.total = s.holder + s.retained := by
  obtain ⟨s,h⟩ := available a o date run
  have valid := (AssignedExecution.exact a o date).mpr run
  exact ⟨s,h,CoveredStatement.agrees a o date run s h,(AssignedSlices.statement a o date valid s h).2.1,
    StatementExact.statement a o date run s h⟩

theorem price : priceRead a o = .ok (o.retained + o.holderRemaining) := by
  obtain ⟨s,_,_,full,_,holder,kept,total⟩ := statement a o date run
  rw [full,total,holder,kept,Nat.add_comm]

theorem joint (domain : AssignedBar.domain a) :
    ∃ r s, shared a r ∧ AssignedSlices.read a r = .ok s ∧ CoveredStatement.report a r = some s ∧
      priceRead a r = .ok (r.retained + r.holderRemaining) ∧ CoveredStatement.exact r s := by
  obtain ⟨arrival,r,ok⟩ := domain
  obtain ⟨s,h,report,_,eq⟩ := statement a r arrival ok
  exact ⟨r,s,(AssignedExecution.exact a r arrival).mpr ok,h,report,price a r arrival ok,eq⟩

end Obligations.Audit.StatementComplete
