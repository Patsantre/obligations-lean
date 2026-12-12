import Audit.CourtCappedAward
import Audit.DamageBoundRestriction

namespace Obligations.Audit.CourtCappedHistory
open Consistency CourtOffsetConsistency CourtAwardEvidence CourtAwardRange CourtAwardHistory CourtCappedAward Damages

/-- Обратный расчёт по сумме после платежей. Верхняя граница зависит от
того, покрывает ли наблюдаемая сумма вместе с платежами установленные потери. -/
def restrict (range : Awards) (loss cap paid total : Nat) : Option Awards :=
  match range with
  | .openMinimum => none
  | .interval first last =>
    let gross := total + paid
    if gross < loss ∧ gross < cap then none
    else
      let hi := if gross < loss then gross-cap else gross
      let lo := if total = 0 then 0 else if loss < gross then gross else gross-cap
      interval? (max first lo) (min last hi)

theorem restrict_exact (range : Awards) (loss cap paid total n : Nat) :
    (∃ r, restrict range loss cap paid total = some r ∧ r.admits (some n)) ↔
      range.admits (some n) ∧ n + min (loss-n) cap - paid = total := by
  cases range with
  | openMinimum => simp [restrict,Awards.admits]
  | interval first last =>
    simp only [restrict]
    split
    · simp [Awards.admits]; omega
    · rw [interval_mem]
      simp only [Awards.admits]
      by_cases below : total+paid < loss <;> by_cases above : loss < total+paid <;>
        simp only [below,above,if_true,if_false] <;> split <;> omega

structure Cut (K P : Type) where
  cut : Surety.Moment
  known : Surety.Moment
  file : File K P
  total : Nat

def Cut.view (c : Cut K P) (h : Hearing K P) : Hearing K P :=
  {h with assessment := {h.assessment with cut := c.cut, knownThrough := c.known}}

variable [DecidableEq K] [DecidableEq P]

def window (h : Hearing K P) (terms : TariffFile K P) (c : Cut K P) : Except (Issue K) (Option Awards) := do
  let view := c.view h
  let range ← available view terms c.file
  checkFacts view terms
  if c.file.completeThrough.before c.cut then throw .incomplete
  let restored ← c.file.entries c.cut c.known (fun credit => credit matches .restored _)
  let loss ← c.file.assessLoss restored c.cut c.known
  let cap ← c.file.boundedDamages loss.net c.cut c.known
  let penalty ← c.file.entries c.cut c.known (· == .paidPenalty)
  let damages ← c.file.entries c.cut c.known (· == .paidDamages)
  return restrict range loss.net cap (sumCredits penalty .paidPenalty + sumCredits damages .paidDamages) c.total

def Cut.explains (c : Cut K P) (h : Hearing K P) (terms : TariffFile K P) (n : Nat) :=
  let v := c.view h
  Composition.Witness PenaltyConsistency.model (v.tariffAssessment terms) (some v.assessment.history.accrued) ∧
  Composition.Witness PenaltyConsistency.court v.assessment (some n) ∧
  (c.file.penalty.isSome → v.readFiled c.file = .ok n) ∧
  ∃ p d, balancesAt v.assessment c.file n = .ok (p,d) ∧ p+d = c.total

theorem numeric_available (h : Hearing K P) (terms : TariffFile K P) (file : File K P)
    (facts : checkFacts h terms = .ok ()) (rangeOk : available h terms file = .ok range) (n : Nat) :
    range.admits (some n) ↔
      Composition.Witness PenaltyConsistency.model (h.tariffAssessment terms) (some h.assessment.history.accrued) ∧
      Composition.Witness PenaltyConsistency.court h.assessment (some n) ∧
      (file.penalty.isSome → h.readFiled file = .ok n) := by
  obtain ⟨inc,valid⟩ := (facts_exact ..).mp facts
  have grounds := valid.2
  change h.assessment.history.findings.review h.assessment.history.accrued.origin = .mayReduce at grounds
  cases checked : h.checkTariff terms file with
  | error err => simp [available,checked,bind,Except.bind] at rangeOk
  | ok unit =>
    have tariff := tariff_witness h terms file inc checked
    cases filed : file.penalty with
    | none =>
      simp [available,checked,grounds,filed,bind,Except.bind,pure,Except.pure] at rangeOk
      subst range
      simpa [tariff] using awards_exact h.assessment valid (some n)
    | some record =>
      cases read : h.readFiled file with
      | error err => simp [available,checked,grounds,filed,read,bind,Except.bind,pure,Except.pure] at rangeOk
      | ok amount =>
        simp [available,checked,grounds,filed,read,bind,Except.bind,pure,Except.pure] at rangeOk
        subst range
        have witness := filed_witness h file valid read
        by_cases same : amount = n
        · subst n; simp [Awards.admits,tariff,witness]
        · simp [Awards.admits,tariff,same]; omega

theorem window_exact (h : Hearing K P) (terms : TariffFile K P) (c : Cut K P)
    (checked : window h terms c = .ok result) (n : Nat) :
    (∃ r, result = some r ∧ r.admits (some n)) ↔ c.explains h terms n := by
  let v := c.view h
  unfold window at checked
  dsimp only at checked
  cases a : available v terms c.file <;> rw [a] at checked
  case error => contradiction
  case ok range =>
    cases f : checkFacts v terms <;> rw [f] at checked
    case error => contradiction
    simp only [bind,Except.bind] at checked
    split at checked
    next => contradiction
    next =>
      cases r : c.file.entries c.cut c.known (fun credit => credit matches .restored _) <;> rw [r] at checked
      case error => contradiction
      case ok restored =>
        cases l : c.file.assessLoss restored c.cut c.known <;> simp only [l,bind,Except.bind,pure,Except.pure] at checked
        case ok loss =>
          cases ceiling : c.file.boundedDamages loss.net c.cut c.known with
          | error e => simp [ceiling,bind,Except.bind] at checked
          | ok cap =>
            rw [ceiling] at checked
            cases p : c.file.entries c.cut c.known (· == .paidPenalty) <;> rw [p] at checked
            case error => contradiction
            case ok ps =>
              cases d : c.file.entries c.cut c.known (· == .paidDamages) <;> rw [d] at checked
              case error => contradiction
              case ok ds =>
                cases checked
                have money : balancesAt v.assessment c.file n =
                    .ok (shares n loss.net cap (sumCredits ps .paidPenalty) (sumCredits ds .paidDamages)) := by
                  obtain ⟨fine,damage⟩ := PenaltyRecovery.offset_settlement_within c.file c.cut c.known n loss
                    restored ps ds cap (fun _ smaller => DamageBoundRestriction.file _ _ _ smaller ceiling) r p d l
                  change (do
                    let report := PenaltyRecovery.settleAmounts c.file (.ok true) .offset (.ok n) (.ok 0) c.cut c.known false
                    return (← report.penalty,← report.damages)) = _
                  simp only [fine,damage,bind,Except.bind,pure,Except.pure,shares]
                rw [restrict_exact,numeric_available v terms c.file f a]
                change (_ ∧ _ ∧ _) ∧ _ ↔ _ ∧ _ ∧ _ ∧ ∃ x y, balancesAt v.assessment c.file n = .ok (x,y) ∧ x+y = _
                rw [money]
                have amount := shares_total n loss.net cap (sumCredits ps .paidPenalty) (sumCredits ds .paidDamages)
                constructor
                · rintro ⟨⟨tariff,court,filed⟩,total⟩
                  exact ⟨tariff,court,filed,_,_,rfl,amount.trans total⟩
                · rintro ⟨tariff,court,filed,x,y,eq,total⟩
                  have pair := Except.ok.inj eq
                  change shares n loss.net cap (sumCredits ps .paidPenalty) (sumCredits ds .paidDamages) = (x,y) at pair
                  rw [pair] at amount
                  exact ⟨⟨tariff,court,filed⟩,amount.symm.trans total⟩

private def meet (left right : Option Awards) : Option Awards := do
  let l ← left
  let r ← right
  overlap l r

private theorem meet_exact (left right : Option Awards) (n : Nat) :
    (∃ r, meet left right = some r ∧ r.admits (some n)) ↔
      (∃ l, left = some l ∧ l.admits (some n)) ∧ (∃ r, right = some r ∧ r.admits (some n)) := by
  cases left <;> cases right <;> simp [meet,overlap_exact]

def review (h : Hearing K P) (terms : TariffFile K P) :
    List (Cut K P) → Except (Issue K) (Option Awards)
  | [] => .ok (some (awards h.assessment.history.accrued.amount h.assessment.history.floor h.assessment.reading))
  | c :: rest => do
    let row ← window h terms c
    let other ← review h terms rest
    return meet row other

theorem review_exact (h : Hearing K P) (terms : TariffFile K P) (cuts : List (Cut K P))
    (checked : review h terms cuts = .ok result) (n : Nat) :
    (∃ r, result = some r ∧ r.admits (some n)) ↔
      (awards h.assessment.history.accrued.amount h.assessment.history.floor h.assessment.reading).admits (some n) ∧
      ∀ c ∈ cuts, c.explains h terms n := by
  induction cuts generalizing result with
  | nil => cases checked; simp
  | cons c rest ih =>
    cases first : window h terms c with
    | error err => simp [review,first,bind,Except.bind] at checked
    | ok row =>
      cases tail : review h terms rest with
      | error err => simp [review,first,tail,bind,Except.bind] at checked
      | ok other =>
        simp [review,first,tail,bind,Except.bind,pure,Except.pure] at checked
        subst result
        rw [meet_exact,window_exact h terms c first,ih tail,
          List.forall_mem_cons]
        exact and_left_comm

/-- Сертификаты для полного возмещения, установленного законного предела
и дела с законной мерой и предварительной договорной оговоркой. -/
theorem legacy_measure (c : Cut K P) (simple : c.file.limitTerms = none)
    (mode : c.file.limit = .full ∨ ∃ cap, c.file.limit = .byLaw cap) :
    ∃ ceiling : Option Nat, ∀ x, c.file.boundedDamages x c.cut c.known = .ok (ceiling.elim x (min x)) := by
  rcases mode with full | ⟨cap,statute⟩
  · exact ⟨none,fun x => by simp [File.boundedDamages,simple,full,Limit.apply,pure,Except.pure,bind,Except.bind,Option.elim]⟩
  · exact ⟨some cap,statutory_bound _ _ _ statute simple⟩

theorem clause_measure (c : Cut K P) (limits : LiabilityCapConsistency.History K P) (file : c.file = limits.file)
    (valid : (LiabilityCapConsistency.model K P).admissible ⟨limits,c.cut,c.known,()⟩) :
    ∃ ceiling : Option Nat, ∀ x, c.file.boundedDamages x c.cut c.known = .ok (ceiling.elim x (min x)) := by
  exact ⟨some (LiabilityCapConsistency.effectiveCeiling limits),fun x => file ▸ LiabilityCapConsistency.amount_result limits x _ _ valid⟩

section Examples
open CourtAwardHistory.Examples

private def dated (s : Snapshot String String) (cap total : Nat) : Cut String String :=
  ⟨s.cut,s.knownThrough,{s.ledger.file with limit := .byLaw cap},total⟩

private def early := dated beforeDecision 2 18
private def later (award cap total : Nat) := dated (afterDecision award total) cap total

example : review hearing terms [early] = .ok (some (.interval 16 16)) ∧
    review hearing terms [early,later 16 2 14] = .ok (some (.interval 16 16)) ∧
    review hearing terms [early,later 16 0 12] = .ok (some (.interval 16 16)) ∧
    review hearing terms [later 30 2 26] = .ok (some (.interval 30 30)) ∧
    review hearing terms [early,later 30 2 26] = .ok none ∧
    review hearing terms [early,later 30 2 26,later 41 2 37] = .error .penaltyEvidence :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

example : review hearing terms [{early with file := beforeDecision.ledger.file, total := 20},
    later 16 2 14] = .ok (some (.interval 16 16)) := rfl

private def pendingIntent (cap : Nat) : Cut String String :=
  {early with file := {early.file with limit := .inAdvance cap .pending}, total := 20}

example : review hearing terms [pendingIntent 20,later 16 2 14] = .ok (some (.interval 16 16)) ∧
    (pendingIntent 20).file.boundedDamages 21 early.cut early.known = .error .intentEvidence ∧
    review hearing terms [pendingIntent 19] = .error .intentEvidence := ⟨rfl,rfl,rfl⟩

/-- Пробел в оценке всех потерь не исключает частного расчёта:
при присуждении 16 непокрыты только 4 из 20. -/
example : (pendingIntent 19).explains hearing terms 16 := by
  have fits := (window_exact hearing terms (pendingIntent 20)
    (result := some (.interval 12 20)) (by rfl) 16).mp
    ⟨_,rfl,by decide,by decide⟩
  obtain ⟨tariff,court,_,_⟩ := fits
  exact ⟨tariff,court,fun recorded => False.elim (Bool.noConfusion (show false = true from recorded)),16,4,rfl,rfl⟩

end Examples
end Obligations.Audit.CourtCappedHistory
