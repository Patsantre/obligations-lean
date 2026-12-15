import Audit.ReadingStatements
import Audit.StatementComplete
import Audit.CoveredStatement
import Audit.StatementExact
import Audit.JournalExact
import Audit.JournalAudit
import Audit.AssignedDelta
import Audit.AssignedGrowth
import Audit.SellerReconciliation

namespace Obligations.Audit.SellerJournal
open SellerSetoff
open Consistency Composition RecipientPayment PaymentAllocation FundedSeries SellerDays
open EpisodeSource Damages SellerEpisode SellerSearch
open ClaimTransfer.Bargain (Attribution)
open MeasuredSearch (Query)
variable {D P I Q R : Type} {s : Sales String P I} {t : Tender s}
variable [DecidableEq D] [DecidableEq P]
variable (h : ThirdPartyClaims.History t Q R) (r : Register D String P)
variable (ev : List (Attribution String P)) (xs : FundedApplications.Input String P)
variable (d : Source String P) (duty ruble : String) (q : Query) (n : Nat)

variable (a : Request P) (reading : AssignedSetoff.Reading)
open SellerBar (facts)
variable (u : Summary) (o : AssignedSetoff.Result P) (v : String → Nat)
open AssignedReconciliation SellerExecution

theorem audit (valid : Shared h r ev xs d duty ruble q n a reading u o v)
    (line : Discharge.Duty String P)
    (snap : AssignedExecution.restored (facts h r xs duty ruble a reading) line)
    (answer : Bool) (checked : JournalAudit.verdict (facts h r xs duty ruble a reading) o line = some answer)
    (m : Nat) (read : AssignedCoverage.priceRead (facts h r xs duty ruble a reading) o = .ok m) :
    (answer = true ↔ m + u.charges.total = u.toSeller + o.holderRemaining) ∧
    (answer = false ↔ u.toSeller + o.holderRemaining < m + u.charges.total) := by
  obtain ⟨eq,lt⟩ := JournalAudit.decideBalance (facts h r xs duty ruble a reading) o line ⟨valid.1.1,rfl⟩ valid.2.2.1 snap answer checked m read
  rw [valid.2.2.2.1] at eq lt
  unfold Summary.toSeller
  exact ⟨eq.trans (by omega),lt.trans (by omega)⟩

theorem common (done : run h r ev xs d duty ruble q n a reading = some (u,o))
    (line : Discharge.Duty String P)
    (snap : AssignedExecution.restored (facts h r xs duty ruble a reading) line)
    (checked : JournalAudit.verdict (facts h r xs duty ruble a reading) o line = some true)
    (m : Nat) (read : AssignedCoverage.priceRead (facts h r xs duty ruble a reading) o = .ok m) :
    ∃ choice, Shared h r ev xs d duty ruble q n a reading u o choice ∧
      m + u.charges.total = u.toSeller + o.holderRemaining := by
  obtain ⟨choice,valid⟩ := (SellerExecution.common_result ..).mp done
  exact ⟨choice,valid,(audit _ _ _ _ _ _ _ _ _ _ _ _ _ _ valid line snap true checked m read).1.mp rfl⟩

/-- При успешном расчёте и чтении цены достаточно проверить пересечения
частей. Отдельное подтверждение соответствия журнала и книги не требуется. -/
theorem reconciliation (done : run h r ev xs d duty ruble q n a reading = some (u,o))
    (m : Nat) (read : AssignedCoverage.priceRead (facts h r xs duty ruble a reading) o = .ok m) :
    let f := facts h r xs duty ruble a reading
    ∃ choice line, Shared h r ev xs d duty ruble q n a reading u o choice ∧
      AssignedExecution.restored f line ∧
      (JournalAudit.fresh f o line = true ↔ m + u.charges.total = u.toSeller + o.holderRemaining) ∧
      (JournalAudit.fresh f o line = false ↔ u.toSeller + o.holderRemaining < m + u.charges.total) := by
  obtain ⟨choice,valid⟩ := (SellerExecution.common_result ..).mp done
  obtain ⟨line,snap,_⟩ := valid.2.2.1.2
  have check := JournalTotal.total (facts h r xs duty ruble a reading) o
    ⟨valid.1.1,rfl⟩ valid.2.2.1 line
  exact ⟨choice,line,valid,snap,audit _ _ _ _ _ _ _ _ _ _ _ _ _ _ valid line snap _ check m read⟩

theorem exactBalance (done : run h r ev xs d duty ruble q n a reading = some (u,o))
    (m : Nat) (read : AssignedCoverage.priceRead (facts h r xs duty ruble a reading) o = .ok m) :
    ∃ choice, Shared h r ev xs d duty ruble q n a reading u o choice ∧
      m + u.charges.total = u.toSeller + o.holderRemaining := by
  obtain ⟨choice,valid⟩ := (SellerExecution.common_result ..).mp done
  obtain ⟨line,snap,_⟩ := valid.2.2.1.2
  have check := JournalExact.verified (facts h r xs duty ruble a reading) o
    ⟨valid.1.1,rfl⟩ valid.2.2.1 line snap
  exact ⟨choice,valid,(audit _ _ _ _ _ _ _ _ _ _ _ _ _ _ valid line snap true check m read).1.mp rfl⟩

theorem exactStatement (done : run h r ev xs d duty ruble q n a reading = some (u,o))
    (report : AssignedSlices.Statement)
    (read : AssignedSlices.read (facts h r xs duty ruble a reading) o = .ok report) :
    ∃ choice, Shared h r ev xs d duty ruble q n a reading u o choice ∧
      report.before = 0 ∧ report.holder = o.holderRemaining ∧
      report.retained + u.charges.total = u.toSeller ∧
      report.total + u.charges.total = u.toSeller + report.holder := by
  obtain ⟨choice,valid⟩ := (SellerExecution.common_result ..).mp done
  let f := facts h r xs duty ruble a reading
  have date : AssignedBar.delivered f := ⟨valid.1.1,rfl⟩
  have produced := (AssignedExecution.exact f o date).mp valid.2.2.1
  obtain ⟨zero,holder,retained,total⟩ := StatementExact.statement f o date produced report read
  rw [valid.2.2.2.1] at retained
  unfold Summary.toSeller
  exact ⟨choice,valid,zero,holder,by omega,by omega⟩

/-- Общая ведомость по подтверждённым участкам строится на каждом
успешном расчёте продавца, включая расчёты без проводок зачёта. -/
theorem covered (done : run h r ev xs d duty ruble q n a reading = some (u,o)) :
    ∃ choice report, Shared h r ev xs d duty ruble q n a reading u o choice ∧
      CoveredStatement.report (facts h r xs duty ruble a reading) o = some report ∧
      report.before = 0 ∧ report.holder = o.holderRemaining ∧
      report.retained + u.charges.total = u.toSeller ∧
      report.total + u.charges.total = u.toSeller + report.holder := by
  obtain ⟨choice,valid⟩ := (SellerExecution.common_result ..).mp done
  let f := facts h r xs duty ruble a reading
  have date : AssignedBar.delivered f := ⟨valid.1.1,rfl⟩
  have produced := (AssignedExecution.exact f o date).mp valid.2.2.1
  obtain ⟨report,ok,zero,holder,retained,total⟩ := CoveredStatement.available f o date produced
  rw [valid.2.2.2.1] at retained
  unfold Summary.toSeller
  exact ⟨choice,report,valid,ok,zero,holder,by omega,by omega⟩

/-- Каждый успешный расчёт продавца даёт одну и ту же выписку при
штатном чтении и при независимом подсчёте подтверждённых участков. -/
theorem complete (done : run h r ev xs d duty ruble q n a reading = some (u,o)) :
    let f := facts h r xs duty ruble a reading
    ∃ choice report, Shared h r ev xs d duty ruble q n a reading u o choice ∧
      AssignedSlices.read f o = .ok report ∧ CoveredStatement.report f o = some report ∧
      AssignedCoverage.priceRead f o = .ok report.total ∧
      report.before = 0 ∧ report.holder = o.holderRemaining ∧
      report.retained + u.charges.total = u.toSeller ∧
      report.total + u.charges.total = u.toSeller + report.holder := by
  obtain ⟨choice,valid⟩ := (SellerExecution.common_result ..).mp done
  let f := facts h r xs duty ruble a reading
  have date : AssignedBar.delivered f := ⟨valid.1.1,rfl⟩
  have produced := (AssignedExecution.exact f o date).mp valid.2.2.1
  obtain ⟨report,ok,agree,price,zero,holder,retained,total⟩ := StatementComplete.statement f o date produced
  rw [valid.2.2.2.1] at retained
  unfold Summary.toSeller
  exact ⟨choice,report,valid,ok,agree,price,zero,holder,by omega,by omega⟩

/-- Одни документы и одно распределение денег при двух трактовках.
Отдельные выписки позволяют явно увидеть расхождение в сумме зачёта. -/
theorem both (u' : Summary) (o' : AssignedSetoff.Result P)
    (author : run h r ev xs d duty ruble q n a .sarbash2016 = some (u,o))
    (later : run h r ev xs d duty ruble q n a .plenum54 = some (u',o')) :
    u = u' ∧ ∃ choice first second,
      Shared h r ev xs d duty ruble q n a .sarbash2016 u o choice ∧
      Shared h r ev xs d duty ruble q n a .plenum54 u' o' choice ∧
      AssignedSlices.read (facts h r xs duty ruble a .sarbash2016) o = .ok first ∧
      AssignedSlices.read (facts h r xs duty ruble a .plenum54) o' = .ok second ∧
      ReadingStatements.Compare o o' first second := by
  obtain ⟨eq,_,_,same⟩ := SellerExecution.readings h r ev xs d duty ruble q n a
    .sarbash2016 u o .plenum54 u' o' author later
  obtain ⟨choice,valid⟩ := (SellerExecution.common_result ..).mp author
  have other := (same choice).mp valid
  let f := facts h r xs duty ruble a .sarbash2016
  let b := facts h r xs duty ruble a .plenum54
  have date : AssignedBar.delivered f := ⟨valid.1.1,rfl⟩
  have one := (AssignedExecution.exact f o date).mp valid.2.2.1
  have two := (AssignedExecution.exact b o' date).mp other.2.2.1
  obtain ⟨x,y,hx,hy,comparison⟩ := ReadingStatements.reports f o (.plenum54,a.early) o' date one two
  exact ⟨eq,choice,x,y,valid,other,hx,hy,comparison⟩

end Obligations.Audit.SellerJournal
