import Audit.CourtAwardCandidates

namespace Obligations.Audit.CourtAwardParagraphs
open Consistency CourtOffsetConsistency CourtCappedAward CourtCappedHistory CourtAwardCandidates Damages

variable {K P : Type} [DecidableEq K] [DecidableEq P]

/-- Подтверждённая ведомость и предмет проверки для гл. 5 § 3 либо § 9.
Файл, дата расчёта и дата осведомлённости общие с судебным делом. -/
inductive Basis (h : Hearing K P) (c : Cut K P) where
  | full (ledger : Ledger (c.view h) c.file)
      (mode : c.file.limit = .full) (terms : c.file.limitTerms = none)
  | clause (ledger : Ledger (c.view h) c.file) (limits : LiabilityCapConsistency.History K P)
      (same : limits.file = c.file)
      (valid : (LiabilityCapConsistency.model K P).admissible ⟨limits,c.cut,c.known,()⟩)

private def offsetInputs {h : Hearing K P} {c : Cut K P}
    (l : Ledger (c.view h) c.file) (n : Nat) : Assessment (OffsetDamagesConsistency.History K P) Unit :=
  ⟨⟨c.file,n,l.loss,l.restored,l.penalties,l.damages⟩,c.cut,c.known,()⟩

/-- У обеих ветвей один исход для неустойки и убытков. В договорной ветви
мера, выведенная из оговорки, применяется к потерям сверх присуждения. -/
def supports {h : Hearing K P} {c : Cut K P} (b : Basis h c) (n : Nat) (o : Nat × Nat) : Prop :=
  match b with
  | .full l _ _ =>
    Composition.Witness (OffsetDamagesConsistency.model K P) (offsetInputs l n) o
  | .clause l limits _ _ =>
    ∃ status measure, Composition.Witness (LiabilityCapConsistency.model K P)
      ⟨limits,c.cut,c.known,()⟩ (status,measure) ∧
      let extra := measure (l.loss.net-n)
      let paidP := sumCredits l.penalties .paidPenalty
      let paidD := sumCredits l.damages .paidDamages
      o = (n-paidP-(paidD-extra),extra-paidD-(paidP-n))

theorem supports_exact {h : Hearing K P} {c : Cut K P} (b : Basis h c) (n : Nat) (o : Nat × Nat) :
    supports b n o ↔ balancesAt (c.view h).assessment c.file n = .ok o := by
  cases b with
  | full l mode terms =>
    let a := offsetInputs l n
    have valid : (OffsetDamagesConsistency.model K P).admissible a :=
      ⟨mode,terms,l.rests,l.fines,l.payments,l.assessed⟩
    have read (x : Nat × Nat) (w : Composition.Witness (OffsetDamagesConsistency.model K P) a x) :
        balancesAt (c.view h).assessment c.file n = .ok x := by
      have fine := w.2 () () (.sanction _) rfl
      have damage := w.2 () () (.damages _) rfl
      change (PenaltyRecovery.settleAmounts c.file (.ok true) .offset (.ok n) (.ok 0) c.cut c.known false).penalty = .ok x.1 at fine
      change (PenaltyRecovery.settleAmounts c.file (.ok true) .offset (.ok n) (.ok 0) c.cut c.known false).damages = .ok x.2 at damage
      simp [balancesAt,Cut.view,fine,damage,pure,Except.pure,bind,Except.bind]
    constructor
    · exact read o
    · intro checked
      obtain ⟨x,w⟩ := OffsetDamagesConsistency.offset_realizable a valid
      have eq := Except.ok.inj ((read x w).symm.trans checked)
      exact eq ▸ w
  | clause l limits same valid =>
    have bound (x : Nat) := LiabilityCapConsistency.amount_result limits x c.cut c.known valid
    simp only [same] at bound
    have amount := balances_exact (c.view h) c.file l bound n
    rw [amount]
    constructor
    · rintro ⟨s,m,w,eq⟩
      have action := congrFun w.1.2.1 (l.loss.net-n)
      dsimp only at action eq
      rw [action] at eq
      rw [eq]
      rfl
    · intro result
      obtain ⟨⟨s,m⟩,w⟩ := LiabilityCapConsistency.limit_realizable _ valid
      refine ⟨s,m,w,?_⟩
      have action := congrFun w.1.2.1 (l.loss.net-n)
      dsimp only at action ⊢
      rw [action]
      exact (Except.ok.inj result).symm

/-- Любое присуждение определяет ровно одну пару остатков в каждой из
двух зарегистрированных моделей при доказанных предпосылках её ветви. -/
theorem unique_balances {h : Hearing K P} {c : Cut K P} (b : Basis h c) (n : Nat) :
    ∃ o, supports b n o ∧ ∀ other, supports b n other → other = o := by
  have existsOutcome : ∃ o, supports b n o := by
    cases b with
    | full l mode terms =>
      exact OffsetDamagesConsistency.offset_realizable (offsetInputs l n)
        ⟨mode,terms,l.rests,l.fines,l.payments,l.assessed⟩
    | clause l limits same valid =>
      obtain ⟨⟨s,m⟩,w⟩ := LiabilityCapConsistency.limit_realizable _ valid
      exact ⟨_,s,m,w,rfl⟩
  obtain ⟨o,w⟩ := existsOutcome
  exact ⟨o,w,fun other fits => Except.ok.inj (((supports_exact ..).mp fits).symm.trans ((supports_exact ..).mp w))⟩

/-- Номер записи реестра зависит от основания в материалах конкретной даты. -/
theorem registered_basis {h : Hearing K P} {c : Cut K P} (b : Basis h c) :
    match b with
    | .full .. => Paragraphs.Specializes (OffsetDamagesConsistency.model K P) (Paragraphs.entry ⟨.liability,2⟩).statement
    | .clause .. => Paragraphs.Specializes (LiabilityCapConsistency.model K P) (Paragraphs.entry ⟨.liability,8⟩).statement := by
  cases b
  · exact (CourtOffsetConsistency.registered (K := K) (P := P)).2
  · exact cap_registered

theorem confirmed_exact (h : Hearing K P) (terms : TariffFile K P) (cuts : List (Cut K P))
    (basis : ∀ c ∈ cuts, Basis h c) (checked : candidates h terms cuts = .ok result) (n : Nat) :
    (n,Verdict.confirmed) ∈ result.outcomes ↔
      (CourtAwardRange.awards h.assessment.history.accrued.amount h.assessment.history.floor h.assessment.reading).admits (some n) ∧
      ∃ balances : Cut K P → Nat × Nat, ∀ c, ∀ member : c ∈ cuts,
        Composition.Witness PenaltyConsistency.model ((c.view h).tariffAssessment terms) (some h.assessment.history.accrued) ∧
        Composition.Witness PenaltyConsistency.court (c.view h).assessment (some n) ∧
        (c.file.penalty.isSome → (c.view h).readFiled c.file = .ok n) ∧
        supports (basis c member) n (balances c) ∧ (balances c).1 + (balances c).2 = c.total := by
  rw [candidates_exact h terms cuts checked]
  apply and_congr_right
  intro _
  constructor
  · intro rows
    let balances := fun (c : Cut K P) => ((balancesAt (c.view h).assessment c.file n).toOption).getD (0,0)
    refine ⟨balances,?_⟩
    intro c member
    obtain ⟨tariff,court,filed,p,d,read,total⟩ := rows c member
    have pair : balances c = (p,d) := by simp [balances,read,Except.toOption]
    rw [pair]
    exact ⟨tariff,court,filed,(supports_exact ..).mpr read,total⟩
  · rintro ⟨balances,rows⟩ c member
    obtain ⟨tariff,court,filed,w,total⟩ := rows c member
    exact ⟨tariff,court,filed,_,_,(supports_exact ..).mp w,total⟩

/-- В архиве одного решения дата его известности определяет, внесено ли
оно в рассматриваемую ведомость. Остальные документы передаются целиком:
их даты проверяет обычный расчёт. -/
structure Observation where
  cut : Surety.Moment
  known : Surety.Moment
  total : Nat

def Observation.fromFile (s : Observation) (archive : File K P) : Cut K P :=
  let filed := archive.penalty.filter (fun record => !s.known.before record.known)
  ⟨s.cut,s.known,{archive with penalty := filed},s.total⟩

theorem archived_exact (h : Hearing K P) (terms : TariffFile K P) (archive : File K P)
    (dates : List Observation) (checked : candidates h terms (dates.map (·.fromFile archive)) = .ok result)
    (n : Nat) :
    (n,Verdict.confirmed) ∈ result.outcomes ↔
      (CourtAwardRange.awards h.assessment.history.accrued.amount h.assessment.history.floor h.assessment.reading).admits (some n) ∧
      ∀ date ∈ dates, (date.fromFile archive).explains h terms n := by
  rw [candidates_exact h terms _ checked]
  simp

section Examples
open CourtAwardHistory.Examples

private def archive := (afterDecision 16 16).ledger.file
private def first : Observation := ⟨⟨2,0⟩,⟨2,0⟩,20⟩
private def last : Observation := ⟨⟨4,0⟩,⟨4,0⟩,16⟩
private def cuts := [first.fromFile archive,last.fromFile archive]

private def firstBasis : Basis hearing (first.fromFile archive) :=
  .full ⟨[],[],[],beforeDecision.ledger.loss,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl

private def lastBasis : Basis hearing (last.fromFile archive) :=
  .full ⟨[],[],(afterDecision 16 16).ledger.damages,beforeDecision.ledger.loss,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl

example : supports firstBasis 16 (16,4) ∧ supports lastBasis 16 (16,0) :=
  ⟨(supports_exact ..).mpr rfl,(supports_exact ..).mpr rfl⟩

private def confirmedAmounts := do
  let result ← candidates hearing terms cuts
  return result.outcomes.filterMap (fun (item : Nat × Verdict String) =>
    if item.2 = Verdict.confirmed then some item.1 else none)

example : confirmedAmounts = .ok [16] := rfl

end Examples
end Obligations.Audit.CourtAwardParagraphs
