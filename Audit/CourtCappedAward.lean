import Audit.CourtAwardHistory

namespace Obligations.Audit.CourtCappedAward
open Consistency CourtOffsetConsistency CourtAwardEvidence Damages
open Damages.PenaltyRecovery (settleAmounts)

variable [DecidableEq K] [DecidableEq P]

theorem cap_registered :
    Paragraphs.Specializes (LiabilityCapConsistency.model K P) (Paragraphs.entry ⟨.liability,8⟩).statement :=
  .typeArg K (.typeArg P (.arg inferInstance (.arg inferInstance .direct)))

def balancesAt (a : Assessment PenaltyConsistency.CourtHistory Penalty.MinimumUnitReading) (f : File K P) (n : Nat) :
    Except (Issue K) (Nat × Nat) := do
  let report := settleAmounts f (.ok true) .offset (.ok n) (.ok 0) a.cut a.knownThrough false
  return (← report.penalty,← report.damages)

/-- Расчёт по внесённому решению и проверенному тарифу. Предел берётся
из того же дела, что и доказанные потери и зачтённые платежи. -/
def collect (h : Hearing K P) (terms : TariffFile K P) (f : File K P) : Except (Issue K) (Nat × Nat) := do
  let n ← h.readWithTariff terms f
  checkFacts h terms
  let a := h.assessment
  if f.completeThrough.before a.cut then throw .incomplete
  balancesAt a f n

def shares (award loss cap paidPenalty paidDamages : Nat) : Nat × Nat :=
  let extra := min (loss-award) cap
  (award-paidPenalty-(paidDamages-extra),extra-paidDamages-(paidPenalty-award))

theorem shares_total (award loss cap paidPenalty paidDamages : Nat) :
    (shares award loss cap paidPenalty paidDamages).1 + (shares award loss cap paidPenalty paidDamages).2 =
      award + min (loss-award) cap - (paidPenalty+paidDamages) := by
  simp only [shares]
  omega

/-- Любой промежуточный общий остаток достигается, даже если на части
диапазона присуждений остаток постоянен. -/
theorem attainable_totals (lo hi loss cap paidPenalty paidDamages t : Nat) (sorted : lo ≤ hi) :
    let total := fun n => n + min (loss-n) cap - (paidPenalty+paidDamages)
    (∃ n, (lo ≤ n ∧ n ≤ hi) ∧ (shares n loss cap paidPenalty paidDamages).1 +
      (shares n loss cap paidPenalty paidDamages).2 = t) ↔ total lo ≤ t ∧ t ≤ total hi := by
  dsimp only
  simp only [shares_total]
  constructor
  · rintro ⟨n,limits,rfl⟩
    omega
  · rintro ⟨low,high⟩
    by_cases atLower : lo + min (loss-lo) cap - (paidPenalty+paidDamages) = t
    · exact ⟨lo,⟨Nat.le_refl _,sorted⟩,atLower⟩
    · let gross := t + (paidPenalty+paidDamages)
      by_cases withinLoss : gross ≤ loss
      · exact ⟨gross-cap,by dsimp [gross] at *; omega⟩
      · exact ⟨gross,by dsimp [gross] at *; omega⟩

structure Ledger (h : Hearing K P) (f : File K P) where
  restored : List (Receipt K P)
  penalties : List (Receipt K P)
  damages : List (Receipt K P)
  loss : Loss
  complete : f.completeThrough.before h.assessment.cut = false
  rests : f.entries h.assessment.cut h.assessment.knownThrough (fun c => c matches .restored _) = .ok restored
  fines : f.entries h.assessment.cut h.assessment.knownThrough (· == .paidPenalty) = .ok penalties
  payments : f.entries h.assessment.cut h.assessment.knownThrough (· == .paidDamages) = .ok damages
  assessed : f.assessLoss restored h.assessment.cut h.assessment.knownThrough = .ok loss

structure Evidence (h : Hearing K P) (terms : TariffFile K P) (f : File K P) (n : Nat) extends Ledger h f where
  filed : h.readWithTariff terms f = .ok n
  facts : checkFacts h terms = .ok ()

theorem balances_exact (h : Hearing K P) (f : File K P) (e : Ledger h f)
    (bound : ∀ x, f.boundedDamages x h.assessment.cut h.assessment.knownThrough = .ok (min x cap)) (n : Nat) :
    balancesAt h.assessment f n = .ok (shares n e.loss.net cap (sumCredits e.penalties .paidPenalty)
      (sumCredits e.damages .paidDamages)) := by
  obtain ⟨penalty,damages⟩ := PenaltyRecovery.offset_settlement_bounded f h.assessment.cut h.assessment.knownThrough
    n e.loss e.restored e.penalties e.damages (some cap) bound e.rests e.fines e.payments e.assessed
  simp [balancesAt,bind,Except.bind,pure,Except.pure,penalty,damages,shares,Option.elim]

theorem capped_joint (h : Hearing K P) (terms : TariffFile K P) (f : File K P)
    (e : Evidence h terms f n)
    (bound : ∀ x, f.boundedDamages x h.assessment.cut h.assessment.knownThrough = .ok (min x cap)) :
    Composition.Witness PenaltyConsistency.model (h.tariffAssessment terms) (some h.assessment.history.accrued) ∧
    Composition.Witness PenaltyConsistency.court h.assessment (some n) ∧
    collect h terms f = .ok (shares n e.loss.net cap (sumCredits e.penalties .paidPenalty) (sumCredits e.damages .paidDamages)) := by
  obtain ⟨incident,court⟩ := (facts_exact h terms).mp e.facts
  have filed := e.filed
  cases checked : h.checkTariff terms f with
  | error err => simp [Hearing.readWithTariff,checked,bind,Except.bind] at filed
  | ok unit =>
    have read : h.readFiled f = .ok n := by simpa [Hearing.readWithTariff,checked,bind,Except.bind] using filed
    refine ⟨tariff_witness h terms f incident checked,filed_witness h f court read,?_⟩
    simpa [collect,e.filed,e.facts,e.complete,bind,Except.bind,pure,Except.pure] using
      balances_exact h f e.toLedger bound n

/-- До записи решения учитываются все допустимые присуждения и только те
остатки, которые возвращает денежный расчёт по тому же делу. -/
theorem pending_totals (h : Hearing K P) (terms : TariffFile K P) (f : File K P) (e : Ledger h f)
    (bound : ∀ x, f.boundedDamages x h.assessment.cut h.assessment.knownThrough = .ok (min x cap))
    (facts : checkFacts h terms = .ok ()) (checked : h.checkTariff terms f = .ok ())
    (unfiled : f.penalty = none) (range : CourtAwardRange.available h terms f = .ok (.interval lo hi)) (t : Nat) :
    let total := fun n => n + min (e.loss.net-n) cap -
      (sumCredits e.penalties .paidPenalty + sumCredits e.damages .paidDamages)
    (Composition.Witness PenaltyConsistency.model (h.tariffAssessment terms) (some h.assessment.history.accrued) ∧
      ∃ n p d, Composition.Witness PenaltyConsistency.court h.assessment (some n) ∧
        balancesAt h.assessment f n = .ok (p,d) ∧ p+d = t) ↔ total lo ≤ t ∧ t ≤ total hi := by
  obtain ⟨incident,court⟩ := (facts_exact h terms).mp facts
  have tariff := tariff_witness h terms f incident checked
  have grounds := court.2
  change h.assessment.history.findings.review h.assessment.history.accrued.origin = .mayReduce at grounds
  simp [CourtAwardRange.available,checked,grounds,unfiled,bind,Except.bind,pure,Except.pure] at range
  have allowed (o : Option Nat) := CourtAwardRange.awards_exact h.assessment court o
  simp only [range] at allowed
  obtain ⟨o,w⟩ := PenaltyConsistency.court_realizable _ court
  have inside := (allowed o).mpr w
  have sorted : lo ≤ hi := by
    cases o with
    | none => contradiction
    | some v => exact Nat.le_trans inside.1 inside.2
  apply Iff.trans _ (attainable_totals _ _ _ _ _ _ t sorted)
  constructor
  · rintro ⟨_,n,p,d,ok,read,total⟩
    rw [balances_exact h f e bound n] at read
    have same := Except.ok.inj read
    exact ⟨n,(allowed (some n)).mpr ok,by rw [same]; exact total⟩
  · rintro ⟨n,ok,total⟩
    exact ⟨tariff,n,_,_,(allowed (some n)).mp ok,balances_exact h f e bound n,total⟩

theorem statutory_bound (f : File K P) (cut known : Surety.Moment) (statute : f.limit = .byLaw cap)
    (simple : f.limitTerms = none) (x : Nat) : f.boundedDamages x cut known = .ok (min x cap) := by
  simp [File.boundedDamages,statute,simple,Limit.apply,pure,Except.pure,bind,Except.bind]

theorem clause_joint (h : Hearing K P) (terms : TariffFile K P) (limits : LiabilityCapConsistency.History K P)
    (e : Evidence h terms limits.file n)
    (valid : (LiabilityCapConsistency.model K P).admissible ⟨limits,h.assessment.cut,h.assessment.knownThrough,()⟩) :
    ∃ status measure, Composition.Witness (LiabilityCapConsistency.model K P)
        ⟨limits,h.assessment.cut,h.assessment.knownThrough,()⟩ (status,measure) ∧
      Composition.Witness PenaltyConsistency.model (h.tariffAssessment terms) (some h.assessment.history.accrued) ∧
      Composition.Witness PenaltyConsistency.court h.assessment (some n) ∧
      measure (e.loss.net - n) = min (e.loss.net - n) (LiabilityCapConsistency.effectiveCeiling limits) ∧
      collect h terms limits.file = .ok (shares n e.loss.net (LiabilityCapConsistency.effectiveCeiling limits)
        (sumCredits e.penalties .paidPenalty) (sumCredits e.damages .paidDamages)) := by
  obtain ⟨⟨status,measure⟩,w⟩ := LiabilityCapConsistency.limit_realizable _ valid
  have amounts := LiabilityCapConsistency.amount_result limits
  obtain ⟨tariff,court,result⟩ := capped_joint h terms limits.file e (fun x => amounts x _ _ valid)
  exact ⟨status,measure,w,tariff,court,congrFun w.1.2.1 _,result⟩

section Examples
open CourtAwardHistory.Examples

private def snapshot := afterDecision 16 14
private def view := snapshot.hearing hearing
private def source := snapshot.ledger.file

private def withLaw (cap : Nat) := {source with limit := .byLaw cap}

private def limits (consumer : Bool) : LiabilityCapConsistency.History String String :=
  let proven := fun b => ClaimTransfer.Statutory.Evidence.decided b ⟨0,0⟩
  let statute : StatutoryMeasure String := ⟨"мера",false,some 3⟩
  let clause : CapClause String := ⟨"оговорка",⟨0,0⟩,2,proven false,proven consumer,proven false,proven false,none⟩
  let file := {source with limitTerms := some ⟨source.ref,some statute,some clause⟩}
  ⟨file,statute,clause,3,false,consumer,false⟩

example : collect view terms (withLaw 2) = .ok (14,0) ∧ collect view terms (withLaw 0) = .ok (12,0) ∧
    collect view terms source = .ok (16,0) ∧ collect view terms (limits false).file = .ok (14,0) ∧
    collect view terms (limits true).file = .ok (15,0) := ⟨rfl,rfl,rfl,rfl,rfl⟩

example (consumer : Bool) :
    (LiabilityCapConsistency.model String String).admissible
      ⟨limits consumer,view.assessment.cut,view.assessment.knownThrough,()⟩ :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def evidence (consumer : Bool) : Evidence view terms (limits consumer).file 16 where
  restored := []
  penalties := []
  damages := snapshot.ledger.damages
  loss := snapshot.ledger.loss
  filed := rfl
  facts := rfl
  complete := rfl
  rests := rfl
  fines := rfl
  payments := rfl
  assessed := rfl

example (consumer : Bool) :
    ∃ status measure, Composition.Witness (LiabilityCapConsistency.model String String)
      ⟨limits consumer,view.assessment.cut,view.assessment.knownThrough,()⟩ (status,measure) ∧
      collect view terms (limits consumer).file = .ok (if consumer then (15,0) else (14,0)) := by
  obtain ⟨status,measure,w,_,_,_,sum⟩ := clause_joint view terms (limits consumer) (evidence consumer)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨status,measure,w,by cases consumer <;> exact sum⟩

end Examples
end Obligations.Audit.CourtCappedAward
