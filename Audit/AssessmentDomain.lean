import Audit.AssessmentPath
import Audit.AssessmentChecks

namespace Obligations.Audit.AssessmentDomain
open AssignedSetoff PostingReady AssessmentRoute AssignedExecution AssignedCoverage
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (a : AssignedBar.Input P I) (l : Setoff.Result P)

def idleBook :=
  let f := a.history
  AssignedBar.delivered a ∧ AssessmentReady.compatible f.price f.other f.basis f.notice ∧
  ∃ s g d, f.price.chain.atTime a.cut = .ok s ∧ f.price.snapshot a.cut = .ok (g,d) ∧
    skip f.price f.other f.basis f.notice a.cut s.account.holder s.account.holderBalance g d ∧
    initialLedger (book a d) f.notice a.cut = l

/-- Все ранние выходы и все варианты календаря для одного заявления.
Условия не используют итоговый расчёт зачёта или его сумму. -/
def supports := idleBook a l ∨ ∃ f : PostingStatement.Facts a, BoundaryPlan.consistent f l

theorem sufficient (ok : supports a l) :
    AssignedBar.delivered a ∧ ∃ r, AssignedBar.produced a r ∧ r.ledger = l := by
  rcases ok with idleCase | ⟨f,plan⟩
  · obtain ⟨date,valid,s,g,d,state,snap,stop,rfl⟩ := idleCase
    obtain ⟨r,h,run⟩ := idle _ _ _ _ _ date.1 valid s state g d snap stop
    exact ⟨date,r,run a.reading.1 a.history.awareness a.reading.2,h⟩
  obtain ⟨r,_,valid,h,_⟩ := (BoundaryPlan.statement f l).mp plan
  exact ⟨f.date,r,(AssignedExecution.exact a r f.date).mp valid,h⟩

theorem necessary (date : AssignedBar.delivered a) (r : Result P) (run : AssignedBar.produced a r) :
    supports a r.ledger := by
  let f := a.history
  have ok := AssessmentChecks.compatible f.price f.other f.basis f.notice a.cut date.1
    a.reading.1 f.awareness a.reading.2 r run
  obtain ⟨t,s,time,state,_⟩ := assessed_on f.price f.other f.basis f.notice
    a.reading.1 f.awareness a.reading.2 r run
  cases Option.some.inj (date.1.symm.trans time)
  obtain ⟨u,g,d,arrival,snap,_⟩ := assessed_grant f.price f.other f.basis f.notice
    a.reading.1 f.awareness a.reading.2 r run
  cases Option.some.inj (date.1.symm.trans arrival)
  by_cases stop : skip f.price f.other f.basis f.notice a.cut s.account.holder s.account.holderBalance g d
  · obtain ⟨other,h,out⟩ := idle _ _ _ _ _ date.1 ok s state g d snap stop
    have same := out a.reading.1 f.awareness a.reading.2
    unfold AssignedBar.produced at run
    have eq : r = other := Option.some.inj (Except.ok.inj (run.symm.trans same))
    subst other
    exact Or.inl ⟨date,ok,s,g,d,state,snap,stop,h.symm⟩
  cases g with
  | none => exact False.elim (stop (.inl rfl))
  | some g =>
    have addr : f.notice.recipient = s.account.holder := by
      by_cases h : f.notice.recipient = s.account.holder
      · exact h
      exact False.elim (stop (.inr (.inl h)))
    have valid : invalid f.price f.basis f.notice = false := by
      cases h : invalid f.price f.basis f.notice
      · rfl
      exact False.elim (stop (.inr (.inr (.inl h))))
    have live : closed a.cut s.account.holderBalance g d = false := by
      cases h : closed a.cut s.account.holderBalance g d
      · rfl
      exact False.elim (stop (.inr (.inr (.inr (.inl ⟨g,rfl,h⟩)))))
    have later : ¬future a.cut f.other f.basis f.notice :=
      fun h => stop (.inr (.inr (.inr (.inr h))))
    obtain ⟨k,find,order,opened,x,y,ds,active,passive,calendar⟩ :=
      AssessmentPath.advance _ _ _ _ _ date.1 ok s state g d snap addr valid live later
        a.reading.1 f.awareness a.reading.2 r run
    let facts : PostingStatement.Facts a :=
      ⟨date,ok,s,state,g,d,snap,addr,valid,live,k,find,order,opened,x,y,active,passive,ds,calendar⟩
    exact Or.inr ⟨facts,(BoundaryPlan.agreement facts r.ledger).mpr
      ((PostingLimit.exact facts r.ledger).mpr ((PostingStatement.criterion facts r.ledger).mp ⟨r,run,rfl⟩))⟩

theorem domain : AssignedBar.domain a ↔ ∃ ledger, supports a ledger := by
  constructor
  · rintro ⟨date,r,run⟩
    exact ⟨_,necessary a date r run⟩
  · rintro ⟨ledger,h⟩
    obtain ⟨date,r,run,_⟩ := sufficient a ledger h
    exact ⟨date,r,run⟩

theorem statement : supports a l ↔ AssignedBar.delivered a ∧
    ∃ r report, shared a r ∧ r.ledger = l ∧
      AssignedSlices.read a r = .ok report ∧ CoveredStatement.report a r = some report ∧
      priceRead a r = .ok (r.retained + r.holderRemaining) ∧ CoveredStatement.exact r report := by
  constructor
  · intro h
    obtain ⟨date,r,run,eq⟩ := sufficient a l h
    obtain ⟨report,read,same,_,parts⟩ := StatementComplete.statement a r date run
    exact ⟨date,r,report,(AssignedExecution.exact a r date).mpr run,eq,read,same,
      StatementComplete.price a r date run,parts⟩
  · rintro ⟨date,r,_,valid,rfl,_⟩
    exact necessary a date r ((AssignedExecution.exact a r date).mp valid)

theorem unique (other : Setoff.Result P) (left : supports a l) (right : supports a other) :
    l = other := by
  obtain ⟨_,r,h,rfl⟩ := sufficient a l left
  obtain ⟨_,s,k,rfl⟩ := sufficient a other right
  unfold AssignedBar.produced at h k
  exact congrArg Result.ledger (Option.some.inj (Except.ok.inj (h.symm.trans k)))

end Obligations.Audit.AssessmentDomain
