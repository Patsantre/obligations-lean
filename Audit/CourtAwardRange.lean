import Audit.CourtOffsetConsistency

namespace Obligations.Audit.CourtAwardRange
open Consistency PenaltyConsistency CourtOffsetConsistency

inductive Awards where
  | openMinimum
  | interval (first last : Nat)
  deriving DecidableEq

def awards (amount floor : Nat) (reading : Penalty.MinimumUnitReading) : Awards :=
  if amount ≤ floor then .interval amount amount
  else if amount = 1 then
    match reading with
    | .bookGap => .openMinimum
    | .keepMinimum => .interval 1 1
  else .interval (max 1 floor) (amount-1)

def Awards.admits : Awards → Option Nat → Prop
  | .openMinimum,none => True
  | .interval first last,some n => first ≤ n ∧ n ≤ last
  | _,_ => False

theorem awards_exact (a : Assessment CourtHistory Penalty.MinimumUnitReading)
    (valid : court.admissible a) (choice : Option Nat) :
    (awards a.history.accrued.amount a.history.floor a.reading).admits choice ↔
      Composition.Witness court a choice := by
  have grounds := valid.2
  change a.history.findings.review a.history.accrued.origin = .mayReduce at grounds
  have possible : Composition.Witness court a choice ↔ court.possible a choice := by
    refine ⟨And.left,fun ok => ⟨ok,?_⟩⟩
    intro _ _ lower bound
    change lower ≤ min a.history.accrued.amount a.history.floor at bound
    cases choice with
    | none => change lower = 0; rw [ok.2.1] at bound; omega
    | some n => exact Nat.le_trans bound ok.2.1
  rw [possible]
  cases size : a.history.accrued.amount with
  | zero =>
    cases choice <;> simp [court,awards,Awards.admits,Penalty.decideAmount,size,Option.any,
      bind,Except.bind,pure,Except.pure] <;> split <;> simp_all
  | succ k =>
    cases k with
    | zero =>
      cases f : a.history.floor <;> cases r : a.reading <;> cases choice <;>
        simp [court,awards,Awards.admits,Penalty.decideAmount,size,f,r,grounds,Option.any,
          bind,Except.bind,pure,Except.pure] <;> repeat' first | (split <;> simp_all) | omega
    | succ k =>
      by_cases high : k+2 ≤ a.history.floor <;> cases choice <;>
        simp [court,awards,Awards.admits,Penalty.decideAmount,size,high,grounds,Option.any,
          bind,Except.bind,pure,Except.pure] <;> repeat' first | (split <;> simp_all) | omega


def balances [DecidableEq K] [DecidableEq P] (a : Assessment CourtHistory Penalty.MinimumUnitReading)
    (ledger : OffsetDamagesConsistency.History K P) (n : Nat) :=
  let report := Damages.PenaltyRecovery.settleAmounts ledger.file (.ok true) .offset (.ok n) (.ok 0)
    a.cut a.knownThrough false
  (report.penalty,report.damages)

private theorem computed [DecidableEq K] [DecidableEq P]
    (a : Assessment CourtHistory Penalty.MinimumUnitReading) (ledger : OffsetDamagesConsistency.History K P)
    (joined : fits a ledger (.settled n p d)) : balances a ledger n = (.ok p,.ok d) := by
  obtain ⟨_,_,all⟩ := joined
  exact Prod.ext (all () () (.sanction _) rfl) (all () () (.damages _) rfl)

theorem settled_exact [DecidableEq K] [DecidableEq P] (a : Assessment CourtHistory Penalty.MinimumUnitReading)
    (ledger : OffsetDamagesConsistency.History K P) (valid : court.admissible a)
    (records : (OffsetDamagesConsistency.model K P).admissible (settlement a ledger 0))
    (n p d : Nat) :
    fits a ledger (.settled n p d) ↔
      (awards a.history.accrued.amount a.history.floor a.reading).admits (some n) ∧
        balances a ledger n = (.ok p,.ok d) := by
  constructor
  · intro joined
    exact ⟨(awards_exact a valid _).mpr joined.1,computed a ledger joined⟩
  · rintro ⟨allowed,result⟩
    obtain ⟨o,choice,joined⟩ := extend_award a ledger records _ ((awards_exact a valid (some n)).mp allowed)
    cases o with
    | openMinimum => contradiction
    | settled v x y =>
      cases choice
      have eq := (computed a ledger joined).symm.trans result
      cases eq
      exact joined

theorem open_exact (a : Assessment CourtHistory Penalty.MinimumUnitReading)
    (ledger : OffsetDamagesConsistency.History K P) [DecidableEq K] [DecidableEq P]
    (valid : court.admissible a) :
    fits a ledger .openMinimum ↔ (awards a.history.accrued.amount a.history.floor a.reading).admits none := by
  constructor
  · exact fun joined => (awards_exact a valid _).mpr joined.1
  · intro admits
    have w := (awards_exact a valid none).mp admits
    exact ⟨w,w.1.1,w.1.2.1,w.1.2.2.1⟩

/-- Все достижимые общие остатки также образуют целый интервал. -/
theorem totals_exact [DecidableEq K] [DecidableEq P] (a : Assessment CourtHistory Penalty.MinimumUnitReading)
    (ledger : OffsetDamagesConsistency.History K P) (valid : court.admissible a)
    (records : (OffsetDamagesConsistency.model K P).admissible (settlement a ledger 0))
    (span : awards a.history.accrued.amount a.history.floor a.reading = .interval lo hi) (t : Nat) :
    let paid := Damages.sumCredits ledger.penalties .paidPenalty + Damages.sumCredits ledger.damages .paidDamages
    (∃ n p d, fits a ledger (.settled n p d) ∧ p+d = t) ↔
      max lo ledger.loss.net - paid ≤ t ∧ t ≤ max hi ledger.loss.net - paid := by
  dsimp only
  have limits (n : Nat) : Composition.Witness court a (some n) ↔ lo ≤ n ∧ n ≤ hi := by
    rw [← awards_exact a valid,span]; rfl
  constructor
  · rintro ⟨n,p,d,joined,rfl⟩
    have bounds := (limits n).mp joined.1
    rw [settled_total a ledger joined]
    omega
  · intro allowed
    obtain ⟨choice,w⟩ := court_realizable a valid
    have live := (awards_exact a valid _).mpr w
    rw [span] at live
    have sorted : lo ≤ hi := by
      cases choice with
      | none => contradiction
      | some v => exact Nat.le_trans live.1 live.2
    let paid := Damages.sumCredits ledger.penalties .paidPenalty + Damages.sumCredits ledger.damages .paidDamages
    have attainable : ∃ n, (lo ≤ n ∧ n ≤ hi) ∧ max n ledger.loss.net - paid = t := by
      change max lo ledger.loss.net - paid ≤ t ∧ t ≤ max hi ledger.loss.net - paid at allowed
      by_cases low : max lo ledger.loss.net - paid = t
      · exact ⟨lo,⟨Nat.le_refl _,sorted⟩,low⟩
      · exact ⟨t+paid,by omega⟩
    obtain ⟨n,bound,amount⟩ := attainable
    obtain ⟨o,choice,joined⟩ := extend_award a ledger records _ ((limits n).mpr bound)
    cases o with
    | openMinimum => contradiction
    | settled v p d =>
      cases choice
      exact ⟨_,p,d,joined,(settled_total a ledger joined).trans amount⟩

/-- До решения представляется весь диапазон по проверенному тарифу.
Внесённое решение ограничивает диапазон присуждённой суммой. -/
def available [DecidableEq K] [DecidableEq P] (h : Hearing K P) (terms : TariffFile K P)
    (file : Damages.File K P) : Except (Damages.Issue K) Awards := do
  h.checkTariff terms file
  let a := h.assessment
  if a.history.findings.review a.history.accrued.origin != .mayReduce then throw .penaltyEvidence
  match file.penalty with
  | none => return awards a.history.accrued.amount a.history.floor a.reading
  | some _ => let n ← h.readFiled file; return .interval n n

theorem available_exact [DecidableEq K] [DecidableEq P] (h : Hearing K P) (terms : TariffFile K P)
    (ledger : OffsetDamagesConsistency.History K P) (incident : PenaltyConsistency.model.admissible (h.tariffAssessment terms))
    (valid : court.admissible h.assessment)
    (records : (OffsetDamagesConsistency.model K P).admissible (settlement h.assessment ledger 0))
    (accepted : available h terms ledger.file = .ok range) (choice : Option Nat) :
    range.admits choice ↔ Composition.Witness PenaltyConsistency.model (h.tariffAssessment terms)
      (some h.assessment.history.accrued) ∧ ∃ o, fits h.assessment ledger o ∧ o.award = choice ∧
        (ledger.file.penalty.isSome → ∃ n, h.readFiled ledger.file = .ok n ∧ choice = some n) := by
  have grounds := valid.2
  change h.assessment.history.findings.review h.assessment.history.accrued.origin = .mayReduce at grounds
  cases checked : h.checkTariff terms ledger.file with
  | error err => simp [available,checked,bind,Except.bind] at accepted
  | ok unit =>
    have tariff := tariff_witness h terms ledger.file incident checked
    cases filed : ledger.file.penalty with
    | none =>
      simp [available,checked,grounds,filed,bind,Except.bind,pure,Except.pure] at accepted
      subst range
      simp only [filed,Option.isSome, Bool.false_eq_true,false_implies,and_true]
      constructor
      · intro allowed
        obtain ⟨o,eq,joined⟩ := extend_award _ ledger records choice ((awards_exact _ valid choice).mp allowed)
        exact ⟨tariff,o,joined,eq⟩
      · rintro ⟨_,o,joined,rfl⟩
        exact (awards_exact _ valid _).mpr joined.1
    | some record =>
      cases read : h.readFiled ledger.file with
      | error err => simp [available,checked,grounds,filed,read,bind,Except.bind,pure,Except.pure] at accepted
      | ok n =>
        simp [available,checked,grounds,filed,read,bind,Except.bind,pure,Except.pure] at accepted
        subst range
        obtain ⟨p,d,joined⟩ := filed_joint h ledger valid records read
        cases choice with
        | none =>
          simp [Awards.admits,filed,read]
        | some v =>
          constructor
          · rintro ⟨lower,upper⟩
            have eq : n = v := Nat.le_antisymm lower upper
            subst v
            exact ⟨tariff,.settled n p d,joined,rfl,fun _ => ⟨n,rfl,rfl⟩⟩
          · rintro ⟨_,_,_,_,only⟩
            obtain ⟨x,seen,eq⟩ := only (by simp [filed])
            cases seen
            cases eq
            exact ⟨Nat.le_refl _,Nat.le_refl _⟩

example : awards 40 0 .bookGap = .interval 1 39 ∧ awards 40 12 .bookGap = .interval 12 39 ∧
    awards 40 40 .bookGap = .interval 40 40 ∧ awards 0 0 .bookGap = .interval 0 0 ∧
    awards 1 0 .bookGap = .openMinimum ∧ awards 1 0 .keepMinimum = .interval 1 1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

example [DecidableEq K] [DecidableEq P] (a : Assessment CourtHistory Penalty.MinimumUnitReading)
    (ledger : OffsetDamagesConsistency.History K P) (valid : court.admissible a)
    (records : (OffsetDamagesConsistency.model K P).admissible (settlement a ledger 0))
    (accrued : a.history.accrued.amount = 40) (floor : a.history.floor = 12)
    (loss : ledger.loss.net = 100)
    (paid : Damages.sumCredits ledger.penalties .paidPenalty + Damages.sumCredits ledger.damages .paidDamages = 80)
    (t : Nat) : (∃ n p d, fits a ledger (.settled n p d) ∧ p+d = t) ↔ t = 20 := by
  have span : awards a.history.accrued.amount a.history.floor a.reading = .interval 12 39 := by
    rw [accrued,floor]; rfl
  apply (totals_exact a ledger valid records span t).trans
  rw [loss,paid]
  omega

end Obligations.Audit.CourtAwardRange
