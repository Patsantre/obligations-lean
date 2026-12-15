import Audit.PostingReady
import Audit.StatementComplete

namespace Obligations.Audit.PostingStatement
open AssignedSetoff PostingReady AssignedCoverage
variable {P I : Type} [DecidableEq P] [DecidableEq I]

/-- Факты, при которых расчёт доходит до сравнения вариантов уведомления.
Ни проводки, ни сумма зачёта, ни успех итогового расчёта не предполагаются. -/
structure Facts (a : AssignedBar.Input P I) where
  date : AssignedBar.delivered a
  ok : AssessmentReady.compatible a.history.price a.history.other a.history.basis a.history.notice
  s : ClaimTransfer.ChainState String P a.history.price.chain.base.claim.quantity
  state : a.history.price.chain.atTime a.cut = .ok s
  g : ClaimTransfer.GrantedPart
  d : Discharge.Duty String P
  snap : a.history.price.snapshot a.cut = .ok (some g,d)
  addr : a.history.notice.recipient = s.account.holder
  valid : (!a.history.basis.established ||
    a.history.notice.declarant != a.history.price.chain.base.claim.debtor ||
    a.history.notice.active.target.debtor != a.history.price.chain.base.claim.creditor ||
    a.history.notice.active.target.creditor != a.history.price.chain.base.claim.debtor ||
    a.history.notice.limit == some 0) = false
  live : (s.account.holderBalance == 0 && !d.case.ends.any (fun e =>
    e.when == a.cut && e.part.lo < g.part.hi && g.part.lo < e.part.hi)) = false
  counter : Discharge.Duty String P
  find : a.history.other.findDuty a.history.notice.active.target = .ok counter
  order : counter.case.schedule.opens.before a.history.basis.arisen = false
  opened : a.cut.before counter.case.schedule.opens = false
  asked : Subsidiary.Portion
  range : Subsidiary.Portion
  active : counter.range a.history.notice.active.extent = .ok asked
  passive : d.range a.history.notice.passive.extent = .ok range
  dates : ClaimTransfer.Defences.NoticeDates
  calendar : ClaimTransfer.Defences.originalNoticeDates a.history.price.chain a.cut
    {awareness := a.history.awareness} = .ok dates

variable {a : AssignedBar.Input P I} (f : Facts a) (l : Setoff.Result P)

def admissible :=
  BoundaryAgreement.ready (trials (AssignedExecution.book a f.d) f.s.account.holder
    a.history.notice f.asked (AssignedSetoff.intersect f.g.part f.range)
    a.reading.1 f.counter a.history.basis.arisen a.cut) f.dates a.history.notice a.reading.2 l ∧
  l.applied a.history.notice.id ≤ f.s.account.holderBalance

theorem criterion : (∃ r, AssignedBar.produced a r ∧ r.ledger = l) ↔ admissible f l :=
  assess _ _ _ _ a.reading.1 a.history.awareness a.reading.2 _ f.date.1 f.ok f.s f.state
    f.g f.d f.snap f.addr f.valid f.live f.counter f.find f.order f.opened f.asked f.range
    f.active f.passive f.dates f.calendar l

theorem statement : admissible f l ↔
    ∃ r report, AssignedExecution.shared a r ∧ r.ledger = l ∧
      AssignedSlices.read a r = .ok report ∧ CoveredStatement.report a r = some report ∧
      priceRead a r = .ok (r.retained + r.holderRemaining) ∧ CoveredStatement.exact r report := by
  rw [← criterion]
  constructor
  · rintro ⟨r,run,eq⟩
    obtain ⟨report,h,same,_,parts⟩ := StatementComplete.statement a r f.date run
    exact ⟨r,report,(AssignedExecution.exact a r f.date).mpr run,eq,h,same,
      StatementComplete.price a r f.date run,parts⟩
  · rintro ⟨r,_,shared,eq,_⟩
    exact ⟨r,(AssignedExecution.exact a r f.date).mp shared,eq⟩

theorem unique (other : Setoff.Result P) (left : admissible f l) (right : admissible f other) :
    l = other := by
  obtain ⟨r,h,rfl⟩ := (criterion f l).mpr left
  obtain ⟨s,k,rfl⟩ := (criterion f other).mpr right
  unfold AssignedBar.produced at h k
  exact congrArg Result.ledger (Option.some.inj (Except.ok.inj (h.symm.trans k)))

end Obligations.Audit.PostingStatement
