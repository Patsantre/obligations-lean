import Audit.CourtAwardParagraphs

namespace Obligations.Audit.CourtArchiveRealization
open Consistency CourtOffsetConsistency CourtAwardEvidence CourtAwardRange CourtCappedHistory CourtAwardParagraphs Damages

variable {K P : Type} [DecidableEq K] [DecidableEq P]

def courtRange (h : Hearing K P) := awards h.assessment.history.accrued.amount h.assessment.history.floor h.assessment.reading

private theorem base_inhabited (h : Hearing K P) : ∃ choice, (courtRange h).admits choice := by
  unfold courtRange awards
  split
  · exact ⟨some _,Nat.le_refl _,Nat.le_refl _⟩
  · split
    · cases h.assessment.reading
      · exact ⟨none,trivial⟩
      · exact ⟨some 1,Nat.le_refl _,Nat.le_refl _⟩
    · exact ⟨some _,Nat.le_refl _,by omega⟩

/-- Предпосылки проверяются на каждой дате отдельно. Сумма из архивного
решения считывается из самого документа, когда он доступен на эту дату. -/
structure Checked (h : Hearing K P) (terms : TariffFile K P) (file : File K P)
    (dates : List Observation) : Prop where
  facts : ∀ s ∈ dates, checkFacts ((s.fromFile file).view h) terms = .ok ()
  tariff : ∀ s ∈ dates, ((s.fromFile file).view h).checkTariff terms (s.fromFile file).file = .ok ()
  document : ∀ s ∈ dates, ∀ record, (s.fromFile file).file.penalty = some record →
    ((s.fromFile file).view h).readFiled (s.fromFile file).file = .ok record.decision.awarded
  accounts : ∀ s ∈ dates, Nonempty (Basis h (s.fromFile file))

def visible (file : File K P) (dates : List Observation) (record : PenaltyAward K P) :=
  ∃ s ∈ dates, (s.fromFile file).file.penalty = some record

private theorem original {file : File K P} {s : Observation}
    (seen : (s.fromFile file).file.penalty = some record) : file.penalty = some record := by
  cases archived : file.penalty with
  | none => simp [Observation.fromFile,archived,Option.filter] at seen
  | some doc =>
    simp [Observation.fromFile,archived,Option.filter] at seen
    exact congrArg some seen.2

structure Outcome where
  choice : Option Nat
  balances : Surety.Moment → Surety.Moment → Option (Nat × Nat)

def fits (h : Hearing K P) (terms : TariffFile K P) (file : File K P)
    (dates : List Observation) (o : Outcome) : Prop :=
  (courtRange h).admits o.choice ∧ ∀ s ∈ dates,
    let c := s.fromFile file
    let v := c.view h
    Composition.Witness PenaltyConsistency.model (v.tariffAssessment terms) (some h.assessment.history.accrued) ∧
    Composition.Witness PenaltyConsistency.court v.assessment o.choice ∧
    (∀ record, c.file.penalty = some record → o.choice = some record.decision.awarded) ∧
    match o.choice with
    | none => PenaltyConsistency.court.gap v.assessment () ∧ o.balances s.cut s.known = none
    | some n => ∃ pair, o.balances s.cut s.known = some pair ∧ ∀ b : Basis h c, supports b n pair

/-- Любой размер, допускаемый судом и видимым архивным документом, продолжим
до одного исхода для всех дат. Если книга оставляет вопрос открытым, обе
денежные компоненты также остаются открытыми. -/
theorem extends_iff (h : Hearing K P) (terms : TariffFile K P) (file : File K P)
    (dates : List Observation) (checks : Checked h terms file dates) (choice : Option Nat) :
    (∃ o, o.choice = choice ∧ fits h terms file dates o) ↔
      (courtRange h).admits choice ∧ ∀ record, visible file dates record → choice = some record.decision.awarded := by
  constructor
  · rintro ⟨o,rfl,allowed,rows⟩
    exact ⟨allowed,fun record ⟨s,hs,seen⟩ => (rows s hs).2.2.1 record seen⟩
  · rintro ⟨allowed,doc⟩
    let money := fun cut known => choice.bind fun n =>
      let s : Observation := ⟨cut,known,0⟩
      (CourtCappedAward.balancesAt ((s.fromFile file).view h).assessment (s.fromFile file).file n).toOption
    refine ⟨⟨choice,money⟩,rfl,allowed,?_⟩
    intro s hs
    let c := s.fromFile file
    let v := c.view h
    obtain ⟨incident,courtValid⟩ := (facts_exact ..).mp (checks.facts s hs)
    have court := (awards_exact v.assessment courtValid choice).mp allowed
    refine ⟨tariff_witness v terms c.file incident (checks.tariff s hs),court,
      fun record seen => doc record ⟨s,hs,seen⟩,?_⟩
    cases choice with
    | none => exact ⟨⟨court.1.1,court.1.2.1,court.1.2.2.1⟩,rfl⟩
    | some n =>
      obtain ⟨b⟩ := checks.accounts s hs
      obtain ⟨pair,supported,_⟩ := unique_balances b n
      have read := (supports_exact ..).mp supported
      refine ⟨pair,?_,fun b' => (supports_exact b' n pair).mpr read⟩
      exact congrArg Except.toOption read

theorem jointly_realizable (h : Hearing K P) (terms : TariffFile K P) (file : File K P)
    (dates : List Observation) (checks : Checked h terms file dates) : ∃ o, fits h terms file dates o := by
  suffices possible : ∃ choice, (courtRange h).admits choice ∧
      ∀ record, visible file dates record → choice = some record.decision.awarded by
    obtain ⟨choice,ok⟩ := possible
    obtain ⟨o,_,w⟩ := (extends_iff h terms file dates checks choice).mpr ok
    exact ⟨o,w⟩
  by_cases filed : ∃ record, visible file dates record
  · obtain ⟨record,s,hs,seen⟩ := filed
    let c := s.fromFile file
    let v := c.view h
    have valid := ((facts_exact ..).mp (checks.facts s hs)).2
    have w := filed_witness v c.file valid (checks.document s hs record seen)
    refine ⟨some record.decision.awarded,(awards_exact v.assessment valid _).mpr w,?_⟩
    rintro other ⟨t,_,seen'⟩
    have same := Option.some.inj ((original seen).symm.trans (original seen'))
    rw [same]
  · obtain ⟨choice,ok⟩ := base_inhabited h
    exact ⟨choice,ok,fun record seen => False.elim (filed ⟨record,seen⟩)⟩

def matchesTotals (o : Outcome) (dates : List Observation) :=
  ∀ s ∈ dates, ∃ pair, o.balances s.cut s.known = some pair ∧ pair.1 + pair.2 = s.total

theorem observed_exact (h : Hearing K P) (terms : TariffFile K P) (file : File K P)
    (dates : List Observation) (checks : Checked h terms file dates)
    (read : CourtAwardCandidates.candidates h terms (dates.map (·.fromFile file)) = .ok result)
    (n : Nat) :
    (n,CourtAwardCandidates.Verdict.confirmed) ∈ result.outcomes ↔
      ∃ o, o.choice = some n ∧ fits h terms file dates o ∧ matchesTotals o dates := by
  rw [archived_exact h terms file dates read]
  constructor
  · rintro ⟨allowed,rows⟩
    have filings : ∀ record, visible file dates record → some n = some record.decision.awarded := by
      rintro record ⟨s,hs,seen⟩
      have reported := (rows s hs).2.2.1 (by simp [seen])
      exact congrArg some (Except.ok.inj (reported.symm.trans (checks.document s hs record seen)))
    obtain ⟨o,chosen,valid⟩ := (extends_iff h terms file dates checks _).mpr ⟨allowed,filings⟩
    refine ⟨o,chosen,valid,?_⟩
    intro s hs
    have branch := (valid.2 s hs).2.2.2
    rw [chosen] at branch
    obtain ⟨pair,saved,all⟩ := branch
    obtain ⟨b⟩ := checks.accounts s hs
    have calculated := (supports_exact ..).mp (all b)
    obtain ⟨p,d,reported,total⟩ := (rows s hs).2.2.2
    have same := Except.ok.inj (calculated.symm.trans reported)
    exact ⟨pair,saved,by rw [same]; exact total⟩
  · rintro ⟨o,chosen,valid,totals⟩
    refine ⟨chosen ▸ valid.1,?_⟩
    intro s hs
    obtain ⟨tariff,court,document,branch⟩ := valid.2 s hs
    rw [chosen] at court document branch
    obtain ⟨pair,saved,all⟩ := branch
    obtain ⟨b⟩ := checks.accounts s hs
    obtain ⟨other,saved',total⟩ := totals s hs
    have same := Option.some.inj (saved.symm.trans saved')
    refine ⟨tariff,court,?_,pair.1,pair.2,(supports_exact ..).mp (all b),by rw [same]; exact total⟩
    intro present
    cases seen : (s.fromFile file).file.penalty with
    | none => simp [seen] at present
    | some record =>
      rw [Option.some.inj (document record seen)]
      exact checks.document s hs record seen

/-- В расшифровке общей суммы может быть указан только один из двух остатков. -/
structure Detail extends Observation where
  penalty : Option Nat := none
  damages : Option Nat := none

def Detail.accepts (s : Detail) (pair : Nat × Nat) : Bool :=
  (s.penalty == none || s.penalty == some pair.1) &&
  (s.damages == none || s.damages == some pair.2)

private def detailAt (h : Hearing K P) (file : File K P) (n : Nat) (s : Detail) : Bool :=
  let c := s.toObservation.fromFile file
  match CourtCappedAward.balancesAt (c.view h).assessment c.file n with
  | .ok pair => s.accepts pair
  | .error _ => false

/-- Дополнительная сверка подтверждённого размера. Открытый вопрос книги,
ошибка подготовки дела и ранее выявленная неполнота доказательств сохраняются. -/
def reviewDetails (h : Hearing K P) (terms : TariffFile K P) (file : File K P) (details : List Detail) :=
  let cuts := (details.map Detail.toObservation).map (·.fromFile file)
  (CourtAwardCandidates.candidates h terms cuts).map fun result =>
    {result with outcomes := result.outcomes.map fun (entry : Nat × CourtAwardCandidates.Verdict K) =>
      let (n,v) := entry
      (n,match v with
        | .confirmed => if details.all (detailAt h file n) then .confirmed else .excluded
        | other => other)}

private theorem detailAt_exact (h : Hearing K P) (terms : TariffFile K P) (file : File K P)
    (checks : Checked h terms file dates) (valid : fits h terms file dates o)
    (chosen : o.choice = some n) (s : Detail) (seen : s.toObservation ∈ dates) :
    detailAt h file n s = true ↔
      ∃ pair, o.balances s.cut s.known = some pair ∧ s.accepts pair = true := by
  have branch := (valid.2 _ seen).2.2.2
  rw [chosen] at branch
  obtain ⟨pair,saved,all⟩ := branch
  obtain ⟨b⟩ := checks.accounts _ seen
  have read := (supports_exact ..).mp (all b)
  simp [detailAt,read,saved]

theorem reviewDetails_exact (h : Hearing K P) (terms : TariffFile K P) (file : File K P)
    (details : List Detail) (checks : Checked h terms file (details.map Detail.toObservation))
    (read : reviewDetails h terms file details = .ok result) (n : Nat) :
    (n,CourtAwardCandidates.Verdict.confirmed) ∈ result.outcomes ↔
      ∃ o, o.choice = some n ∧ fits h terms file (details.map Detail.toObservation) o ∧
        matchesTotals o (details.map Detail.toObservation) ∧
        ∀ s ∈ details, ∃ pair, o.balances s.cut s.known = some pair ∧ s.accepts pair = true := by
  cases base : CourtAwardCandidates.candidates h terms ((details.map Detail.toObservation).map (·.fromFile file)) with
  | error => simp only [reviewDetails,base,Except.map,Except.ok.injEq,Except.noConfusion] at read
  | ok reviewed =>
    simp only [reviewDetails,base,Except.map,Except.ok.injEq,Except.noConfusion] at read
    subst result
    have old := observed_exact h terms file _ checks base n
    constructor
    · intro member
      obtain ⟨⟨m,v⟩,hm,eq⟩ := List.mem_map.mp member
      have same := congrArg Prod.fst eq
      change m = n at same
      subst m
      cases v with
      | excluded | pending => cases eq
      | confirmed =>
        by_cases ok : details.all (detailAt h file n) = true
        · obtain ⟨o,chosen,valid,totals⟩ := old.mp hm
          exact ⟨o,chosen,valid,totals,fun s hs =>
            (detailAt_exact h terms file checks valid chosen s (List.mem_map.mpr ⟨s,hs,rfl⟩)).mp
              (List.all_eq_true.mp ok s hs)⟩
        · simp [ok] at eq
    · rintro ⟨o,chosen,valid,totals,parts⟩
      have ok := List.all_eq_true.mpr (fun s hs =>
        (detailAt_exact h terms file checks valid chosen s (List.mem_map.mpr ⟨s,hs,rfl⟩)).mpr (parts s hs))
      exact List.mem_map.mpr ⟨_,old.mpr ⟨o,chosen,valid,totals⟩,by simp [ok]⟩

theorem repeated_total (o : Outcome) (totals : matchesTotals o dates) (a b : Observation)
    (first : a ∈ dates) (second : b ∈ dates) (cut : a.cut = b.cut) (known : a.known = b.known) :
    a.total = b.total := by
  obtain ⟨x,one,hx⟩ := totals a first
  obtain ⟨y,two,hy⟩ := totals b second
  rw [cut,known,two] at one
  cases Option.some.inj one
  exact hx.symm.trans hy

section Examples
open CourtAwardHistory.Examples

private def small (r : Penalty.MinimumUnitReading) : Hearing String String :=
  let a := hearing.assessment
  {hearing with assessment := {a with reading := r, history := {a.history with accrued := ⟨.contract,1⟩,floor := 0}}}

private def agreement : TariffFile String String :=
  {terms with clause := {terms.clause with tariff := PenaltyConsistency.fixed 1},agreed := 1,fixedClause := rfl}

private def archive := beforeDecision.ledger.file
private def day (total : Nat) : Observation := ⟨⟨2,0⟩,⟨2,0⟩,total⟩

private theorem complete (r : Penalty.MinimumUnitReading) (total : Nat) :
    Checked (small r) agreement archive [day total] := by
  constructor <;> intro s hs <;> have eq : s = day total := by simpa using hs
  all_goals subst s
  · rfl
  · dsimp only [small,agreement,terms,hearing,archive,beforeDecision,Observation.fromFile,Cut.view,day,Hearing.checkTariff]
    rfl
  · intro record seen; contradiction
  · exact ⟨.full ⟨[],[],[],beforeDecision.ledger.loss,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl⟩

example (total : Nat) : ∃ o, fits (small .bookGap) agreement archive [day total] o ∧
    o.choice = none ∧ o.balances ⟨2,0⟩ ⟨2,0⟩ = none := by
  obtain ⟨o,w⟩ := jointly_realizable _ _ _ _ (complete .bookGap total)
  have no : o.choice = none := by
    have allowed := w.1
    cases eq : o.choice with
    | none => rfl
    | some n => rw [eq] at allowed; contradiction
  have branch := (w.2 _ (.head _)).2.2.2
  rw [no] at branch
  exact ⟨o,w,no,branch.2⟩

example (total : Nat) : ∃ o, fits (small .keepMinimum) agreement archive [day total] o ∧
    o.choice = some 1 ∧ o.balances ⟨2,0⟩ ⟨2,0⟩ = some (1,19) := by
  obtain ⟨o,w⟩ := jointly_realizable _ _ _ _ (complete .keepMinimum total)
  have one : o.choice = some 1 := by
    have allowed := w.1
    cases eq : o.choice with
    | none => rw [eq] at allowed; contradiction
    | some n =>
      rw [eq] at allowed
      change 1 ≤ n ∧ n ≤ 1 at allowed
      rw [Nat.le_antisymm allowed.2 allowed.1]
  have branch := (w.2 _ (.head _)).2.2.2
  rw [one] at branch
  obtain ⟨pair,saved,all⟩ := branch
  obtain ⟨b⟩ := (complete .keepMinimum total).accounts _ (.head _)
  have answer := (supports_exact ..).mp (all b)
  have expected : CourtCappedAward.balancesAt (((day total).fromFile archive).view (small .keepMinimum)).assessment
      ((day total).fromFile archive).file 1 = .ok (1,19) := rfl
  exact ⟨o,w,one,by simpa [Except.ok.inj (answer.symm.trans expected)] using saved⟩

example : ¬ ∃ o, matchesTotals o [day 20,day 19] := by
  rintro ⟨o,totals⟩
  have wrong := repeated_total o totals (day 20) (day 19) (.head _) (.tail _ (.head _)) rfl rfl
  exact (by decide : (20 : Nat) ≠ 19) wrong

private def datedDetails (early late : Option Nat) : List Detail :=
  [⟨day 20,none,early⟩,⟨⟨⟨4,0⟩,⟨4,0⟩,16⟩,none,late⟩]

private def checkSixteen (early late : Option Nat) := do
  let r ← reviewDetails hearing terms (afterDecision 16 16).ledger.file (datedDetails early late)
  return (r.outcomes.find? fun (entry : Nat × CourtAwardCandidates.Verdict String) => entry.1 == 16).map Prod.snd

example : checkSixteen (some 4) (some 0) = .ok (some .confirmed) ∧
    checkSixteen none (some 0) = .ok (some .confirmed) ∧
    checkSixteen (some 0) (some 4) = .ok (some .excluded) := ⟨rfl,rfl,rfl⟩

end Examples
end Obligations.Audit.CourtArchiveRealization
