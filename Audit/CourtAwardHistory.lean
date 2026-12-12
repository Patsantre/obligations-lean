import Audit.CourtAwardEvidence

namespace Obligations.Audit.CourtAwardHistory
open Consistency PenaltyConsistency CourtOffsetConsistency CourtAwardRange CourtAwardEvidence

def interval? (lo hi : Nat) : Option Awards :=
  if lo ≤ hi then some (.interval lo hi) else none

theorem interval_mem (lo hi n : Nat) :
    (∃ r, interval? lo hi = some r ∧ r.admits (some n)) ↔ lo ≤ n ∧ n ≤ hi := by
  by_cases ok : lo ≤ hi <;> simp [interval?,ok,Awards.admits] <;> omega

/-- Размер присуждения должен объяснить наблюдаемый общий остаток. -/
def restrictTotal (range : Awards) (loss paid total : Nat) : Option Awards :=
  match range with
  | .openMinimum => none
  | .interval lo hi =>
    let gross := total + paid
    if loss > gross then none
    else if total = 0 || loss = gross then interval? lo (min hi gross)
    else interval? (max lo gross) (min hi gross)

theorem restrictTotal_exact (range : Awards) (loss paid total n : Nat) :
    (∃ r, restrictTotal range loss paid total = some r ∧ r.admits (some n)) ↔
      range.admits (some n) ∧ max n loss - paid = total := by
  cases range with
  | openMinimum => simp [restrictTotal,Awards.admits]
  | interval lo hi =>
    simp only [restrictTotal]
    split
    · simp [Awards.admits]; omega
    · split <;> rw [interval_mem] <;> simp_all [Awards.admits] <;> omega

/-- В строке сохранены проверенный диапазон присуждения и денежные
сведения на дату оценки. -/
structure TotalObservation where
  allowed : Awards
  loss : Nat
  paid : Nat
  total : Nat

def TotalObservation.accepts (row : TotalObservation) (n : Nat) :=
  row.allowed.admits (some n) ∧ max n row.loss - row.paid = row.total

def overlap : Awards → Awards → Option Awards
  | .interval l h,.interval l' h' => interval? (max l l') (min h h')
  | _,_ => none

theorem overlap_exact (left right : Awards) (n : Nat) :
    (∃ r, overlap left right = some r ∧ r.admits (some n)) ↔
      left.admits (some n) ∧ right.admits (some n) := by
  cases left <;> cases right <;> simp only [overlap]
  all_goals first | rw [interval_mem] | skip
  all_goals simp [Awards.admits] <;> omega

private def TotalObservation.narrow (row : TotalObservation) (range : Awards) :=
  (overlap range row.allowed).bind fun common => restrictTotal common row.loss row.paid row.total

private theorem narrow_exact (row : TotalObservation) (range : Awards) (n : Nat) :
    (∃ r, row.narrow range = some r ∧ r.admits (some n)) ↔ range.admits (some n) ∧ row.accepts n := by
  have common := overlap_exact range row.allowed n
  cases eq : overlap range row.allowed with
  | none =>
    simp [eq] at common
    simp [TotalObservation.narrow,eq,TotalObservation.accepts]
    exact fun h k => (common h k).elim
  | some both =>
    simp [eq] at common
    simp only [TotalObservation.narrow,eq,Option.bind]
    rw [restrictTotal_exact,common]
    exact and_assoc

def matchingTotals (range : Awards) : List TotalObservation → Option Awards
  | [] => some range
  | row :: rest => (row.narrow range).bind (matchingTotals · rest)

theorem matchingTotals_exact (range : Awards) (obs : List TotalObservation) (n : Nat) :
    (∃ r, matchingTotals range obs = some r ∧ r.admits (some n)) ↔
      range.admits (some n) ∧ ∀ row ∈ obs, row.accepts n := by
  induction obs generalizing range with
  | nil => simp [matchingTotals]
  | cons row rest ih =>
    cases first : row.narrow range with
    | none =>
      have excluded := narrow_exact row range n
      simp [first] at excluded
      simp [matchingTotals,first,List.mem_cons]
      exact fun fits allowed => (excluded fits allowed).elim
    | some next =>
      have step := narrow_exact row range n
      simp [first] at step
      simp only [matchingTotals,first,Option.bind]
      rw [ih,step,List.forall_mem_cons]
      exact and_assoc

def observeTotal [DecidableEq K] [DecidableEq P] (h : Hearing K P) (terms : TariffFile K P)
    (ledger : OffsetDamagesConsistency.History K P) (t : Nat) : Except (Damages.Issue K) TotalObservation := do
  let range ← checkedRange h terms ledger
  return ⟨range,ledger.loss.net,Damages.sumCredits ledger.penalties .paidPenalty +
    Damages.sumCredits ledger.damages .paidDamages,t⟩

theorem observation_exact [DecidableEq K] [DecidableEq P] (h : Hearing K P) (terms : TariffFile K P)
    (ledger : OffsetDamagesConsistency.History K P)
    (observed : observeTotal h terms ledger t = .ok row) (n : Nat) :
    row.accepts n ↔ Composition.Witness PenaltyConsistency.model (h.tariffAssessment terms)
      (some h.assessment.history.accrued) ∧ ∃ p d, fits h.assessment ledger (.settled n p d) ∧ p+d = t ∧
        (ledger.file.penalty.isSome → h.readFiled ledger.file = .ok n) := by
  cases checked : checkedRange h terms ledger with
  | error err => simp [observeTotal,checked,bind,Except.bind] at observed
  | ok range =>
    obtain ⟨available,⟨incident,valid⟩,_,records⟩ := (checkedRange_exact ..).mp checked
    simp [observeTotal,checked,bind,Except.bind,pure,Except.pure] at observed
    subst row
    unfold TotalObservation.accepts
    rw [available_exact h terms ledger incident valid records available]
    constructor
    · rintro ⟨⟨tariff,o,joined,choice,agree⟩,total⟩
      cases o with
      | openMinimum => contradiction
      | settled v p d =>
        cases choice
        refine ⟨tariff,p,d,joined,(settled_total _ _ joined).trans total,fun present => ?_⟩
        obtain ⟨award,read,eq⟩ := agree present
        cases eq
        exact read
    · rintro ⟨tariff,p,d,joined,total,agree⟩
      exact ⟨⟨tariff,.settled n p d,joined,rfl,fun present => ⟨n,agree present,rfl⟩⟩,
        (settled_total _ _ joined).symm.trans total⟩

structure Snapshot (K P : Type) where
  cut : Surety.Moment
  knownThrough : Surety.Moment
  ledger : OffsetDamagesConsistency.History K P
  total : Nat

def Snapshot.hearing (s : Snapshot K P) (h : Hearing K P) : Hearing K P :=
  {h with assessment := {h.assessment with cut := s.cut,knownThrough := s.knownThrough}}

variable [DecidableEq K] [DecidableEq P]

def Snapshot.valid (s : Snapshot K P) (h : Hearing K P) (terms : TariffFile K P) :=
  let view := s.hearing h
  PenaltyConsistency.model.admissible (view.tariffAssessment terms) ∧ court.admissible view.assessment ∧
  (OffsetDamagesConsistency.model K P).admissible (settlement view.assessment s.ledger 0)

def Snapshot.explains (s : Snapshot K P) (h : Hearing K P) (terms : TariffFile K P) (n : Nat) :=
  let view := s.hearing h
  Composition.Witness PenaltyConsistency.model (view.tariffAssessment terms) (some view.assessment.history.accrued) ∧
    ∃ p d, fits view.assessment s.ledger (.settled n p d) ∧ p+d = s.total ∧
      (s.ledger.file.penalty.isSome → view.readFiled s.ledger.file = .ok n)

def readSnapshots (h : Hearing K P) (terms : TariffFile K P) :
    List (Snapshot K P) → Except (Damages.Issue K) (List TotalObservation)
  | [] => .ok []
  | s :: rest => do
    let row ← observeTotal (s.hearing h) terms s.ledger s.total
    return row :: (← readSnapshots h terms rest)

private theorem readSnapshots_exact (h : Hearing K P) (terms : TariffFile K P) (cuts : List (Snapshot K P))
    (read : readSnapshots h terms cuts = .ok rows) (n : Nat) :
    (∀ row ∈ rows, row.accepts n) ↔ ∀ s ∈ cuts, s.explains h terms n := by
  induction cuts generalizing rows with
  | nil => cases read; simp
  | cons s rest ih =>
    cases first : observeTotal (s.hearing h) terms s.ledger s.total with
    | error err => simp [readSnapshots,first,bind,Except.bind] at read
    | ok row =>
      cases tail : readSnapshots h terms rest with
      | error err => simp [readSnapshots,first,tail,bind,Except.bind] at read
      | ok other =>
        simp [readSnapshots,first,tail,bind,Except.bind,pure,Except.pure] at read
        subst rows
        simp only [List.forall_mem_cons]
        exact and_congr (observation_exact _ _ _ first n)
          (ih tail)

def reviewDates (h : Hearing K P) (terms : TariffFile K P) (cuts : List (Snapshot K P)) :=
  (readSnapshots h terms cuts).map (matchingTotals
    (awards h.assessment.history.accrued.amount h.assessment.history.floor h.assessment.reading))

theorem reviewDates_exact (h : Hearing K P) (terms : TariffFile K P) (cuts : List (Snapshot K P))
    (read : reviewDates h terms cuts = .ok result) (n : Nat) :
    (∃ r, result = some r ∧ r.admits (some n)) ↔
      (awards h.assessment.history.accrued.amount h.assessment.history.floor h.assessment.reading).admits (some n) ∧
      ∀ s ∈ cuts, s.explains h terms n := by
  cases checked : readSnapshots h terms cuts with
  | error err => simp [reviewDates,checked,Except.map] at read
  | ok rows =>
    simp [reviewDates,checked,Except.map] at read
    subst result
    rw [matchingTotals_exact,readSnapshots_exact h terms cuts checked]

example : matchingTotals (.interval 12 39) [⟨.interval 12 39,20,0,20⟩] = some (.interval 12 20) ∧
    matchingTotals (.interval 12 39) [⟨.interval 12 39,20,0,20⟩,⟨.interval 16 16,20,4,16⟩] =
      some (.interval 16 16) ∧
    matchingTotals (.interval 12 39) [⟨.interval 12 39,20,0,20⟩,⟨.interval 30 30,20,4,26⟩] = none ∧
    matchingTotals .openMinimum [⟨.openMinimum,0,0,0⟩] = none := ⟨rfl,rfl,rfl,rfl⟩

namespace Examples

private def delivery : Damages.Ref String String :=
  ⟨"поставка","товар","просрочка","Д","К",⟨1,0⟩⟩

def hearing : Hearing String String :=
  let findings : Penalty.Findings := {debtor := .other, courtRaisedAndDiscussed := true, clearlyDisproportionate := true}
  ⟨delivery,"рубль",⟨1,0⟩,⟨⟨⟨.contract,40⟩,findings,12⟩,⟨2,0⟩,⟨2,0⟩,.bookGap⟩⟩

def terms : TariffFile String String :=
  let i : Penalty.Incident String String :=
    ⟨delivery.duty,delivery.debtor,delivery.creditor,.contract,fun d => if d = 1 then some 100 else none,fun _ => .liable⟩
  let c : Penalty.Clause String :=
    {debtId := i.debtId,form := .signedDocument,agreedForThisBreach := true,tariff := fixed 40}
  ⟨⟨i,c,40,0,false,false,rfl⟩,delivery,"рубль"⟩

def beforeDecision : Snapshot String String :=
  let head : Damages.Head String := ⟨"ущерб",⟨2,0⟩,.decided true ⟨2,0⟩,.actual (.established 20 ⟨2,0⟩)⟩
  let file : Damages.File String String :=
    {ref := delivery,market := {place := "склад",currency := "рубль"},completeThrough := ⟨2,0⟩,heads := [head]}
  ⟨⟨2,0⟩,⟨2,0⟩,⟨file,40,⟨20,0,0,0⟩,[],[],[]⟩,20⟩

def afterDecision (award observed : Nat) : Snapshot String String :=
  let receipt : Damages.Receipt String String := ⟨delivery,"платёж","рубль",⟨3,0⟩,⟨3,0⟩,.paidDamages,4⟩
  let record : Damages.PenaltyAward String String := ⟨delivery,"рубль",.offset,⟨40,40,award⟩,⟨1,0⟩,⟨4,0⟩⟩
  let ledger := beforeDecision.ledger
  let file := {ledger.file with completeThrough := ⟨4,0⟩,receipts := [receipt],penalty := some record}
  ⟨⟨4,0⟩,⟨4,0⟩,{ledger with file,damages := [receipt]},observed⟩

example : beforeDecision.valid hearing terms ∧ ∀ n t, (afterDecision n t).valid hearing terms := by
  constructor
  · exact ⟨⟨rfl,⟨100,rfl⟩,rfl⟩,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro n t
    exact ⟨⟨rfl,⟨100,rfl⟩,rfl⟩,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

example : reviewDates hearing terms [beforeDecision] = .ok (some (.interval 12 20)) ∧
    reviewDates hearing terms [beforeDecision,afterDecision 16 16] = .ok (some (.interval 16 16)) ∧
    reviewDates hearing terms [afterDecision 30 26] = .ok (some (.interval 30 30)) ∧
    reviewDates hearing terms [beforeDecision,afterDecision 30 26] = .ok none ∧
    reviewDates hearing terms [beforeDecision,afterDecision 41 37] = .error .penaltyEvidence :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Указание общего остатка 40 само по себе не подтверждает увеличение
убытков с 20 до 40. Нужна соответствующая запись в деле. -/
example :
    let ledger := beforeDecision.ledger
    let claimed := {beforeDecision with ledger := {ledger with loss := ⟨40,0,0,0⟩},total := 40}
    let b := afterDecision 30 30
    let omitted := {b with ledger := {b.ledger with damages := []}}
    reviewDates hearing terms [claimed] = .error (.conflictingEntry delivery.episode) ∧
    reviewDates hearing terms [omitted] = .error (.conflictingEntry delivery.episode) ∧
    reviewDates hearing terms [{beforeDecision with ledger := {ledger with file :=
      {ledger.file with completeThrough := ⟨1,0⟩}}}] = .error .incomplete ∧
    reviewDates hearing terms [{beforeDecision with ledger := {ledger with file :=
      {ledger.file with limit := .byLaw 5}}}] = .error .scope := ⟨rfl,rfl,rfl,rfl⟩

end Examples
end Obligations.Audit.CourtAwardHistory
