import Audit.ArchiveAdjustment
import Audit.ArchiveChangeReview
import Audit.RevisedRegistry

namespace Obligations.Audit.ActPayments
open Consistency Composition ArchiveCalendar ArchiveChanges ArchivePeriods ArchiveAdjustment
open CourtAwardParagraphs CourtArchiveRealization CourtCappedHistory Damages
open SettlementPaths (Date)
open Surety (Moment)
variable {K P T : Type} [DecidableEq K] [DecidableEq P]

structure Amounts where
  opening : Nat
  cash : Nat
  deriving DecidableEq

def restored (x : Credit K) := x matches .restored _

def read (c : Cut K P) (n : Nat) : Except (Issue K) Amounts := do
  let f := c.file
  let rs ← f.entries c.cut c.known restored
  let ps ← f.entries c.cut c.known (· == .paidPenalty)
  let ds ← f.entries c.cut c.known (· == .paidDamages)
  let loss ← f.assessLoss rs c.cut c.known
  let extra ← f.boundedDamages (loss.net - n) c.cut c.known
  return ⟨n + extra,sumCredits ps .paidPenalty + sumCredits ds .paidDamages⟩

def amounts (f : Figures) (n : Nat) : Amounts := ⟨gross f n,f.paid⟩

theorem read_exact {h : CourtOffsetConsistency.Hearing K P} {c : Cut K P}
    (b : Basis h c) (n : Nat) : read c n = .ok (amounts (data b) n) := by
  cases b with
  | full l mode terms =>
    have bound (x : Nat) : c.file.boundedDamages x c.cut c.known = .ok x := by
      simp [File.boundedDamages,mode,terms,Limit.apply,pure,Except.pure,bind,Except.bind]
    have eq : c.file.entries c.cut c.known restored = .ok l.restored := l.rests
    have ep := l.fines
    have ed := l.payments
    have el := l.assessed
    simp only [Cut.view] at ep ed el
    simp only [read,eq,ep,ed,el,bound,pure,Except.pure,bind,Except.bind,amounts,data,gross,
      Nat.min_eq_left (Nat.sub_le _ _)]
  | clause l v same ok =>
    have bound (x : Nat) : c.file.boundedDamages x c.cut c.known =
        .ok (min x (LiabilityCapConsistency.effectiveCeiling v)) := by
      rw [← same]
      exact LiabilityCapConsistency.amount_result v x _ _ ok
    have eq : c.file.entries c.cut c.known restored = .ok l.restored := l.rests
    have ep := l.fines
    have ed := l.payments
    have el := l.assessed
    simp only [Cut.view] at ep ed el
    simp only [read,eq,ep,ed,el,bound,pure,Except.pure,bind,Except.bind,amounts,data,gross]

def date (d : Observation) : Date := ⟨(),d.cut,d.known,()⟩

theorem clock (s : Source K P) (d : Observation) (ok : Valid s d) :
    d.known.before d.cut = false :=
  ((CourtAwardEvidence.facts_exact ..).mp (ok.facts d (.head _))).2.1

def ledger (x : Option Amounts) :=
  SettlementSeries.ledger (x.map Amounts.opening) ((x.map Amounts.cash).getD 0)

def posting (d : Observation) (x : Amounts) :=
  let n := x.opening
  let p := x.cash
  Witness PaymentConsistency.distribution (SettlementPaths.pay n (date d) (min p n))
    (SettlementPaths.shares n p) ∧
  Witness PaymentDischargeConsistency.settlement (SettlementPaths.pay n (date d) p)
    (SettlementPaths.settled n p)

theorem posted (d : Observation) (ok : d.known.before d.cut = false) (x : Amounts) :
    posting d x :=
  ⟨SettlementPaths.dist _ _ _ ok,SettlementPaths.final _ _ _ ok⟩

end Obligations.Audit.ActPayments
