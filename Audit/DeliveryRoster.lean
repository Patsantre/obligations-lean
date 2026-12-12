import Obligations.IndividualDeliveryExamples
import Audit.FullDamagesFiles
import Audit.DeliveryParagraphs

namespace Obligations.Audit.DeliveryParagraphs
open Consistency Damages.IndividualDelivery

variable [DecidableEq K] [DecidableEq P]

/-- Наличие документов о замене требует отдельной проверки их действия.
Само присутствие записи ещё не устанавливает выбор убытков взамен вещи. -/
def needsElectionReview (c : Claim K P A) : Bool :=
  c.damagesInstead.isSome || !c.substituteHeads.isEmpty || !c.substitutePayments.isEmpty

def delayClaims (r : Roster K P A) :=
  r.claims.filter fun c => c.thing == r.thing && !needsElectionReview c

def electionClaims (r : Roster K P A) :=
  r.claims.filter fun c => c.thing == r.thing && needsElectionReview c

theorem delay_claim_exact (r : Roster K P A) (c : Claim K P A) :
    c ∈ delayClaims r ↔ c ∈ r.claims ∧ c.thing = r.thing ∧ needsElectionReview c = false := by
  simp [delayClaims,List.mem_filter]

theorem election_claim_exact (r : Roster K P A) (c : Claim K P A) :
    c ∈ electionClaims r ↔ c ∈ r.claims ∧ c.thing = r.thing ∧ needsElectionReview c = true := by
  simp [electionClaims,List.mem_filter]

private def numbered : (xs : List α) → List {x // x ∈ xs}
  | [] => []
  | x :: xs => ⟨x,.head _⟩ :: (numbered xs).map (fun i => ⟨i.val,.tail _ i.property⟩)

private theorem numbered_complete (xs : List α) (i : {x // x ∈ xs}) : i ∈ numbered xs := by
  obtain ⟨x,mem⟩ := i
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    cases mem with
    | head => exact .head _
    | tail _ h =>
      exact .tail _ (List.mem_map.mpr ⟨⟨x,h⟩,ih h,rfl⟩)

abbrev DelayIndex (r : Roster K P A) := {c // c ∈ delayClaims r}

def delayIndices (r : Roster K P A) : List (DelayIndex r) := numbered (delayClaims r)

theorem delay_indices_complete (r : Roster K P A) (i : DelayIndex r) : i ∈ delayIndices r :=
  numbered_complete _ i

def automaticRegister (r : Roster K P A) (cut known : Surety.Moment)
    (evidence : ∀ i : DelayIndex r, DelayLossEvidence i.val cut known) :
    DelayLossRegister (DelayIndex r) K P A :=
  ⟨r,Subtype.val,fun i => (evidence i).history⟩

theorem automatic_valid (r : Roster K P A) (cut known : Surety.Moment)
    (evidence : ∀ i : DelayIndex r, DelayLossEvidence i.val cut known)
    (clock : known.before cut = false) (complete : r.completeThrough.before cut = false)
    (unique : ∀ i : DelayIndex r, r.claimRecords i.val.matter.file.ref = [i.val])
    (debtor : ∀ i : DelayIndex r, i.val.matter.file.ref.debtor = r.debtor) :
    (delayLossFamily (DelayIndex r) K P A).admissible
      ⟨automaticRegister r cut known evidence,cut,known,()⟩ :=
  ⟨clock,complete,fun i => ⟨unique i,debtor i,evidence i,rfl⟩⟩

/-- Все записи, оставшиеся после автоматического отбора, имеют явную
причину отдельной проверки. Доказательство использует однозначность ключа. -/
theorem residual_exact (r : Roster K P A) (cut known : Surety.Moment)
    (evidence : ∀ i : DelayIndex r, DelayLossEvidence i.val cut known)
    (valid : (delayLossFamily (DelayIndex r) K P A).admissible
      ⟨automaticRegister r cut known evidence,cut,known,()⟩) (c : Claim K P A) :
    c ∈ missingDelayClaims (automaticRegister r cut known evidence) (delayIndices r) ↔
      c ∈ electionClaims r := by
  rw [missing_delay_exact _ _ cut known valid,election_claim_exact]
  change (c ∈ r.claims ∧ c.thing = r.thing ∧ ¬ ∃ i ∈ delayIndices r, i.val = c) ↔ _
  have listed : (∃ i ∈ delayIndices r, i.val = c) ↔ c ∈ delayClaims r := by
    constructor
    · rintro ⟨i,_,rfl⟩
      exact i.property
    · intro h
      exact ⟨⟨c,h⟩,delay_indices_complete _ _,rfl⟩
  rw [listed,delay_claim_exact]
  by_cases mem : c ∈ r.claims <;> by_cases thing : c.thing = r.thing <;> simp [mem,thing]

/-- В смешанном деле для каждого ключа сохраняется результат штатного
расчёта, включая ошибки доказательств и неоднозначность. -/
def rosterResult (r : Roster K P A) (cut known : Surety.Moment) (ref : Damages.Ref K P) :=
  r.money ref cut known Prod.mk

theorem automatic_outcomes (r : Roster K P A) (cut known : Surety.Moment)
    (evidence : ∀ i : DelayIndex r, DelayLossEvidence i.val cut known)
    (clock : known.before cut = false) (complete : r.completeThrough.before cut = false)
    (unique : ∀ i : DelayIndex r, r.claimRecords i.val.matter.file.ref = [i.val])
    (debtor : ∀ i : DelayIndex r, i.val.matter.file.ref.debtor = r.debtor) :
    let book := automaticRegister r cut known evidence
    ∃ awards, Composition.Witness (delayByParagraph (DelayIndex r) K P A) ⟨book,cut,known,()⟩ awards ∧
      ∀ c ∈ r.claims, c.thing = r.thing →
        (∃ i ∈ delayIndices r, i.val = c ∧
          Composition.Witness (FullDamagesConsistency.model K P (K × Nat))
            ⟨(evidence i).history,cut,known,()⟩ (awardPosition (awards i)) ∧
          rosterResult r cut known c.matter.file.ref = .ok (awards i)) ∨
        (c ∈ electionClaims r ∧ c ∈ missingDelayClaims book (delayIndices r) ∧
          ∀ i : DelayIndex r, i.val.matter.file.ref ≠ c.matter.file.ref) := by
  intro book
  have valid := automatic_valid r cut known evidence clock complete unique debtor
  obtain ⟨awards,w⟩ := delay_by_paragraph_realizable (I := DelayIndex r) (K := K) (P := P) (A := A) ⟨book,cut,known,()⟩ valid
  refine ⟨awards,w,?_⟩
  obtain ⟨other,flat⟩ := delay_family_realizable _ valid
  have sameAwards : other = awards := by
    funext i
    exact Except.ok.inj (((flat.1.1 i).1 r.filings).symm.trans ((w.1.1 i).1 r.filings))
  subst other
  intro c mem thing
  cases h : needsElectionReview c with
  | false =>
    let i : DelayIndex r := ⟨c,(delay_claim_exact r c).mpr ⟨mem,thing,h⟩⟩
    exact Or.inl ⟨i,delay_indices_complete r i,rfl,((Family.witness_iff ..).mp flat).2 i trivial,
      (flat.1.1 i).1 r.filings⟩
  | true =>
    have review := (election_claim_exact r c).mpr ⟨mem,thing,h⟩
    have missing := (residual_exact r cut known evidence valid c).mpr review
    refine Or.inr ⟨review,missing,?_⟩
    intro i same
    have row : c ∈ r.claimRecords i.val.matter.file.ref :=
      List.mem_filter.mpr ⟨mem,by simp [thing,same]⟩
    rw [unique i] at row
    have eq : c = i.val := by simpa [List.mem_cons] using row
    rw [eq] at h
    exact Bool.noConfusion (h.symm.trans ((delay_claim_exact r i.val).mp i.property).2.2)

theorem automatic_complete_iff (r : Roster K P A) (cut known : Surety.Moment)
    (evidence : ∀ i : DelayIndex r, DelayLossEvidence i.val cut known)
    (valid : (delayLossFamily (DelayIndex r) K P A).admissible
      ⟨automaticRegister r cut known evidence,cut,known,()⟩) :
    missingDelayClaims (automaticRegister r cut known evidence) (delayIndices r) = [] ↔
      electionClaims r = [] := by
  have empty (xs : List (Claim K P A)) : xs = [] ↔ ∀ c, c ∉ xs := by
    cases xs with
    | nil => simp
    | cons x xs =>
      exact ⟨(by intro eq; cases eq),fun h => False.elim (h x (.head _))⟩
  rw [empty,empty]
  exact forall_congr' (fun c => not_congr (residual_exact r cut known evidence valid c))

/-- Смешанная выписка с одной отмеченной статьёй замещения и одним
требованием без документов о замене. Проверка охватывает оба порядка. -/
example (r : Roster K P A) (c : Claim K P A) (head : K) :
    let plain := {c with thing := r.thing,damagesInstead := none,substituteHeads := [],substitutePayments := []}
    let marked := {plain with substituteHeads := [head]}
    let first := {r with claims := [plain,marked]}
    let second := {r with claims := [marked,plain]}
    delayClaims first = [plain] ∧ electionClaims first = [marked] ∧
      delayClaims second = [plain] ∧ electionClaims second = [marked] := by
  intro plain marked first second
  simp [delayClaims,electionClaims,first,second,marked,plain,needsElectionReview,List.filter,List.isEmpty]

open Surety (Moment)
variable [DecidableEq A]

/-- Документы для отдельной ветви. Включение стоимости вещи в полный
расчёт требует установленного выбора кредитора на проверяемом срезе. -/
structure ClaimBasis (c : Claim K P A) : Prop where
  liable : c.matter.breach = ⟨c.matter.file.ref,.liable⟩
  terms : c.matter.sanction.usesFiledTerms c.matter.lossRule
    (c.matter.lossChoices.getD ⟨c.matter.file.completeThrough,[]⟩) = true
  contract : c.matter.contract = c.matter.file.ref.contract
  duty : c.matter.principalDuty = c.matter.file.ref.duty

structure ChosenValue (c : Claim K P A) (give : Right → K → Option A) (cut seen : Moment) where
  parties : c.matter.performance.obligation.duty.debtor = c.matter.file.ref.debtor ∧
    c.matter.performance.obligation.duty.creditor = c.matter.file.ref.creditor
  act : A
  action : give c.right c.thing = some act
  content : c.matter.performance.obligation.duty.content = .perform act
  pending : c.matter.performance.obligation.history = .pending
  occurred : cut.before c.matter.file.ref.occurred = false
  due : c.matter.performance.obligation.dueDay ≤ cut.day
  applies : c.applicable.atTime seen = some true
  heads : c.substituteHeads.any (fun id => !c.matter.file.heads.any (·.id == id)) = false
  effective : Moment
  proof : Moment
  elected : c.damagesInstead = some ⟨c.matter.file.ref.creditor,effective,.decided true proof⟩
  timely : cut.before effective = false
  afterBreach : effective.before c.matter.file.ref.occurred = false
  dated : proof.before effective = false
  known : seen.before proof = false

structure ElectionEvidence (c : Claim K P A) (give : Right → K → Option A) (cut seen : Moment)
    extends ClaimBasis c, ChosenValue c give cut seen where
  history : FullDamagesConsistency.History K P
  file : history.file = c.matter.file
  valid : (FullDamagesConsistency.model K P (K × Nat)).admissible ⟨history,cut,seen,()⟩

/-- В документах выделена стоимость вещи, но кредитор не выбирал
замещение. Из расчёта исключаются также связанные со стоимостью поправки. -/
structure ExcludedValue (c : Claim K P A) (cut seen : Moment) where
  choice : c.damagesInstead = none
  marked : c.substituteHeads.isEmpty = false
  heads : c.substituteHeads.any (fun id => !c.matter.file.heads.any (·.id == id)) = false
  pending : c.matter.performance.obligation.history = .pending
  retained : c.matter.byCompensation cut seen = .ok none
  unpaid : (c.matter.file.receipts.filter (fun row => row.ref == c.matter.file.ref &&
    !cut.before row.when && row.credit == .paidDamages && row.amount > 0 &&
    c.substitutePayments.contains row.id)).isEmpty = true

structure IndependentEvidence (c : Claim K P A) (cut seen : Moment)
    extends ClaimBasis c, ExcludedValue c cut seen where
  history : FullDamagesConsistency.History K P
  file : history.file = c.independentFile c.matter.file.ref
  valid : (FullDamagesConsistency.model K P (K × Nat)).admissible ⟨history,cut,seen,()⟩

private theorem full_position (a : Assessment (FullDamagesConsistency.History K P) Unit)
    (valid : (FullDamagesConsistency.model K P (K × Nat)).admissible a) :
    let f := a.history.file
    ∃ award, f.award (some ⟨f.ref,.liable⟩) a.cut a.knownThrough Prod.mk = .ok award ∧
      Composition.Witness (FullDamagesConsistency.model K P (K × Nat)) a (awardPosition award) ∧
      award.damagesDuty = Money.paymentDuty f.ref.debtor f.ref.creditor
        (Prod.mk f.market.currency) award.damages := by
  intro f
  obtain ⟨loss,w⟩ := FullDamagesConsistency.damages_realizable (A := K × Nat) a valid
  obtain ⟨award,read,balance,_⟩ := w.2 () Prod.mk (.award _) rfl
  have duty := FullDamagesConsistency.damages_duty_for_balance a.history a.cut a.knownThrough Prod.mk valid award read
  change a.history.file.award (some ⟨a.history.file.ref,.liable⟩) a.cut a.knownThrough Prod.mk = .ok award at read
  have actual := Except.ok.inj (read.symm.trans (FullDamagesConsistency.full_award a.history a.cut a.knownThrough Prod.mk valid))
  have position : loss = awardPosition award := by
    apply Prod.ext
    · rw [actual]; exact w.1.1
    · exact balance.symm
  exact ⟨award,read,position ▸ w,duty⟩

theorem independent_outcome (r : Roster K P A) (c : Claim K P A)
    (cut seen : Moment) (e : IndependentEvidence c cut seen)
    (clock : seen.before cut = false) (complete : r.completeThrough.before cut = false)
    (entry : r.claimRecords c.matter.file.ref = [c]) (debtor : c.matter.file.ref.debtor = r.debtor) :
    ∃ award, rosterResult r cut seen c.matter.file.ref = .ok award ∧
      Composition.Witness (FullDamagesConsistency.model K P (K × Nat))
        ⟨e.history,cut,seen,()⟩ (awardPosition award) ∧
      award.damagesDuty = Money.paymentDuty c.matter.file.ref.debtor c.matter.file.ref.creditor
        (Prod.mk c.matter.file.market.currency) award.damages := by
  let a : Assessment (FullDamagesConsistency.History K P) Unit := ⟨e.history,cut,seen,()⟩
  have horizon : e.history.file.completeThrough.before cut = false :=
    (FullDamagesConsistency.file_evidence a e.valid).1
  rw [e.file] at horizon
  have computed := r.money_without_value c cut seen Prod.mk entry debtor clock complete horizon
    (congrArg Damages.Breach.ref e.liable) e.contract e.duty e.choice e.marked e.heads e.pending
    e.retained e.unpaid
  obtain ⟨award,read,position,duty⟩ := full_position a e.valid
  dsimp only [a] at read duty
  rw [e.file] at read duty
  change (c.independentFile c.matter.file.ref).award (some ⟨c.matter.file.ref,.liable⟩) cut seen Prod.mk = .ok award at read
  refine ⟨award,?_,position,duty⟩
  simp [rosterResult,computed,Damages.PenaltyRecovery.award,e.terms,e.liable,read,
    pure,Except.pure,bind,Except.bind,Except.mapError]

theorem elected_outcome (r : Roster K P A) (c : Claim K P A) (give : Right → K → Option A)
    (cut seen : Moment) (e : ElectionEvidence c give cut seen)
    (clock : seen.before cut = false) (complete : r.completeThrough.before cut = false)
    (entry : r.claimRecords c.matter.file.ref = [c]) (debtor : c.matter.file.ref.debtor = r.debtor)
    (held : r.initial = .debtor) (unchanged : r.changes = []) :
    r.assess c.matter.file.ref give cut seen = .ok .damagesChosen ∧
    ¬ r.MayObtain c give cut seen ∧
    ∃ award, rosterResult r cut seen c.matter.file.ref = .ok award ∧
      Composition.Witness (FullDamagesConsistency.model K P (K × Nat))
        ⟨e.history,cut,seen,()⟩ (awardPosition award) ∧
      award.damagesDuty = Money.paymentDuty c.matter.file.ref.debtor c.matter.file.ref.creditor
        (Prod.mk c.matter.file.market.currency) award.damages := by
  let a : Assessment (FullDamagesConsistency.History K P) Unit := ⟨e.history,cut,seen,()⟩
  have horizon : e.history.file.completeThrough.before cut = false :=
    (FullDamagesConsistency.file_evidence a e.valid).1
  rw [e.file] at horizon
  obtain ⟨choice,excluded,computed⟩ := r.elected_value c give e.act cut seen e.effective e.proof Prod.mk
    clock complete entry debtor held unchanged (congrArg Damages.Breach.ref e.liable) e.contract
    e.duty e.parties e.action e.content e.pending e.occurred e.due e.applies horizon e.heads
    e.elected e.timely e.afterBreach e.dated e.known
  obtain ⟨award,read,position,duty⟩ := full_position a e.valid
  dsimp only [a] at read duty
  rw [e.file] at read duty
  refine ⟨choice,excluded,award,?_,position,duty⟩
  simp [rosterResult,computed,Damages.PenaltyRecovery.award,e.terms,e.liable,read,
    pure,Except.pure,bind,Except.bind,Except.mapError]

/-- У одного реестра одна функция денежных результатов. Для каждой
записи об этой вещи вывод проверяется по соответствующему комплекту
доказательств, включая записи за пределами первоначального отбора. -/
theorem reviewed_roster_outcomes (r : Roster K P A) (give : Right → K → Option A)
    (cut seen : Moment) (clock : seen.before cut = false) (complete : r.completeThrough.before cut = false)
    (held : r.initial = .debtor) (unchanged : r.changes = [])
    (unique : ∀ c ∈ r.claims, c.thing = r.thing → r.claimRecords c.matter.file.ref = [c])
    (debtor : ∀ c ∈ r.claims, c.thing = r.thing → c.matter.file.ref.debtor = r.debtor)
    (delay : ∀ i : DelayIndex r, DelayLossEvidence i.val cut seen)
    (reviewed : ∀ c ∈ electionClaims r, ElectionEvidence c give cut seen ⊕ IndependentEvidence c cut seen) :
    let book := automaticRegister r cut seen delay
    ∃ awards, Composition.Witness (delayByParagraph (DelayIndex r) K P A) ⟨book,cut,seen,()⟩ awards ∧
      ∀ c ∈ r.claims, c.thing = r.thing →
        ∃ award, rosterResult r cut seen c.matter.file.ref = .ok award ∧
          award.damagesDuty = Money.paymentDuty c.matter.file.ref.debtor c.matter.file.ref.creditor
            (Prod.mk c.matter.file.market.currency) award.damages ∧
          ((∃ i ∈ delayIndices r, i.val = c ∧ awards i = award ∧
            Composition.Witness (FullDamagesConsistency.model K P (K × Nat))
              ⟨(delay i).history,cut,seen,()⟩ (awardPosition award)) ∨
           (∃ h : c ∈ electionClaims r, match reviewed c h with
            | .inl e => Composition.Witness (FullDamagesConsistency.model K P (K × Nat))
                ⟨e.history,cut,seen,()⟩ (awardPosition award) ∧
                r.assess c.matter.file.ref give cut seen = .ok .damagesChosen ∧
                ¬ r.MayObtain c give cut seen
            | .inr e => Composition.Witness (FullDamagesConsistency.model K P (K × Nat))
                ⟨e.history,cut,seen,()⟩ (awardPosition award) ∧
                e.history.file = c.independentFile c.matter.file.ref ∧ c.damagesInstead = none)) := by
  intro book
  have indexed (i : DelayIndex r) := (delay_claim_exact r i.val).mp i.property
  obtain ⟨awards,w,rows⟩ := automatic_outcomes r cut seen delay clock complete
    (fun i => unique i.val (indexed i).1 (indexed i).2.1)
    (fun i => debtor i.val (indexed i).1 (indexed i).2.1)
  refine ⟨awards,w,?_⟩
  intro c mem thing
  rcases rows c mem thing with ⟨i,listed,rfl,loss,read⟩ | ⟨review,_,_⟩
  · exact ⟨awards i,read,(w.1.1 i).2,Or.inl ⟨i,listed,rfl,rfl,loss⟩⟩
  · cases kind : reviewed c review with
    | inl e =>
      obtain ⟨chosen,noThing,award,read,loss,duty⟩ := elected_outcome r c give cut seen
        e clock complete (unique c mem thing) (debtor c mem thing) held unchanged
      refine ⟨award,read,duty,Or.inr ⟨review,?_⟩⟩
      rw [kind]
      exact ⟨loss,chosen,noThing⟩
    | inr e =>
      obtain ⟨award,read,loss,duty⟩ := independent_outcome r c cut seen e clock complete
        (unique c mem thing) (debtor c mem thing)
      refine ⟨award,read,duty,Or.inr ⟨review,?_⟩⟩
      rw [kind]
      exact ⟨loss,e.file,e.choice⟩

theorem mixed_roster_outcomes (r : Roster K P A) (give : Right → K → Option A)
    (cut seen : Moment) (clock : seen.before cut = false) (complete : r.completeThrough.before cut = false)
    (held : r.initial = .debtor) (unchanged : r.changes = [])
    (unique : ∀ c ∈ r.claims, c.thing = r.thing → r.claimRecords c.matter.file.ref = [c])
    (debtor : ∀ c ∈ r.claims, c.thing = r.thing → c.matter.file.ref.debtor = r.debtor)
    (delay : ∀ i : DelayIndex r, DelayLossEvidence i.val cut seen)
    (election : ∀ c ∈ electionClaims r, ElectionEvidence c give cut seen) :
    let book := automaticRegister r cut seen delay
    ∃ awards, Composition.Witness (delayByParagraph (DelayIndex r) K P A) ⟨book,cut,seen,()⟩ awards ∧
      ∀ c ∈ r.claims, c.thing = r.thing →
        ∃ award, rosterResult r cut seen c.matter.file.ref = .ok award ∧
          award.damagesDuty = Money.paymentDuty c.matter.file.ref.debtor c.matter.file.ref.creditor
            (Prod.mk c.matter.file.market.currency) award.damages ∧
          ((∃ i ∈ delayIndices r, i.val = c ∧ awards i = award ∧
            Composition.Witness (FullDamagesConsistency.model K P (K × Nat))
              ⟨(delay i).history,cut,seen,()⟩ (awardPosition award)) ∨
           (∃ h : c ∈ electionClaims r,
            Composition.Witness (FullDamagesConsistency.model K P (K × Nat))
              ⟨(election c h).history,cut,seen,()⟩ (awardPosition award) ∧
            r.assess c.matter.file.ref give cut seen = .ok .damagesChosen ∧
            ¬ r.MayObtain c give cut seen)) := by
  exact reviewed_roster_outcomes r give cut seen clock complete held unchanged unique debtor delay
    (fun c h => .inl (election c h))

/-- Две даты осведомлённости при одной дате оценки и неизменной выписке. -/
theorem election_before_and_after (r : Roster K P A) (c : Claim K P A) (give : Right → K → Option A)
    (cut early seen : Moment) (e : ElectionEvidence c give cut seen)
    (clock : seen.before cut = false) (complete : r.completeThrough.before cut = false)
    (entry : r.claimRecords c.matter.file.ref = [c]) (debtor : c.matter.file.ref.debtor = r.debtor)
    (held : r.initial = .debtor) (unchanged : r.changes = [])
    (initial : early.before cut = false) (identified : c.applicable.atTime early = some true)
    (later : early.before e.proof = true) :
    let ref := c.matter.file.ref
    r.assess ref give cut early = .error (.proof ref.duty) ∧
    rosterResult r cut early ref = .error (.proof ref.duty) ∧
    r.assess ref give cut seen = .ok .damagesChosen ∧ ¬ r.MayObtain c give cut seen ∧
    ∃ award, rosterResult r cut seen ref = .ok award ∧
      Composition.Witness (FullDamagesConsistency.model K P (K × Nat))
        ⟨e.history,cut,seen,()⟩ (awardPosition award) := by
  have horizon : e.history.file.completeThrough.before cut = false :=
    (FullDamagesConsistency.file_evidence (A := K × Nat) ⟨e.history,cut,seen,()⟩ e.valid).1
  rw [e.file] at horizon
  obtain ⟨stop,missing⟩ := r.election_proof_later c give e.act cut early e.effective e.proof Prod.mk
    initial complete entry debtor (congrArg Damages.Breach.ref e.liable) e.contract e.duty e.parties
    e.action e.content e.pending e.occurred e.due identified horizon e.heads e.elected e.timely
    e.afterBreach e.dated later
  obtain ⟨chosen,noThing,award,read,loss,_⟩ :=
    elected_outcome r c give cut seen e clock complete entry debtor held unchanged
  exact ⟨stop,missing,chosen,noThing,award,read,loss⟩

/-- Связь между выбором файла в реестре и моделью произвольного состава
потерь. Ошибка чтения или оценки передаётся вместе с её причиной. -/
theorem selected_file_outcome (r : Roster K P A) (c : Claim K P A)
    (f : Damages.File K P) (cut seen : Moment) (same : f.ref = c.matter.file.ref)
    (full : FullDamagesFiles.full f cut seen)
    (liable : c.matter.breach = ⟨c.matter.file.ref,.liable⟩)
    (terms : c.matter.sanction.usesFiledTerms c.matter.lossRule
      (c.matter.lossChoices.getD ⟨c.matter.file.completeThrough,[]⟩) = true)
    (selected : rosterResult r cut seen c.matter.file.ref =
      (Damages.PenaltyRecovery.award f c.matter.breach c.matter.sanction c.matter.lossRule
        (c.matter.lossChoices.getD ⟨c.matter.file.completeThrough,[]⟩) cut seen Prod.mk).mapError Issue.damages) :
    let a : Assessment (Damages.File K P) Unit := ⟨f,cut,seen,()⟩
    ∃ o, Composition.Witness (FullDamagesFiles.model K P (K × Nat)) a o ∧
      rosterResult r cut seen c.matter.file.ref =
        (o.map (FullDamagesFiles.payment f Prod.mk)).mapError Issue.damages := by
  intro a
  refine ⟨_,(FullDamagesFiles.witness_exact a full _).mpr rfl,?_⟩
  rw [selected]
  have breach : c.matter.breach = ⟨f.ref,.liable⟩ := by rw [same,liable]
  simp only [Damages.PenaltyRecovery.award,terms,if_true,breach,
    FullDamagesFiles.award_exact f cut seen Prod.mk full,bind,Except.bind,pure,Except.pure]
  cases FullDamagesFiles.position f cut seen <;> rfl

/-- Ветвь определяется документами. Допустимость этих документов
проверяется отдельно, до применения расчётного правила. -/
def lossFile (c : Claim K P A) :=
  if c.damagesInstead.isNone && !c.substituteHeads.isEmpty then
    c.independentFile c.matter.file.ref
  else c.matter.file

inductive FileBasis (c : Claim K P A) (give : Right → K → Option A) (cut seen : Moment) : Prop where
  | plain (noneChosen : c.damagesInstead = none) (heads : c.substituteHeads = [])
      (payments : c.substitutePayments = [])
  | excluded (e : ExcludedValue c cut seen)
  | chosen (e : ChosenValue c give cut seen)

theorem loss_file_agrees (r : Roster K P A) (c : Claim K P A) (give : Right → K → Option A)
    (cut seen : Moment) (basis : ClaimBasis c) (route : FileBasis c give cut seen)
    (full : FullDamagesFiles.full c.matter.file cut seen)
    (complete : r.completeThrough.before cut = false)
    (entry : r.claimRecords c.matter.file.ref = [c]) (debtor : c.matter.file.ref.debtor = r.debtor)
    (check : c.damagesInstead.isSome = true → r.unfulfilledForMoney c cut seen) :
    let f := lossFile c
    let pos := FullDamagesFiles.position f cut seen
    Composition.Witness (FullDamagesFiles.model K P (K × Nat)) ⟨f,cut,seen,()⟩ pos ∧
    rosterResult r cut seen c.matter.file.ref =
      (pos.map (FullDamagesFiles.payment f Prod.mk)).mapError Issue.damages ∧
    (c.damagesInstead.isSome = true →
      r.assess c.matter.file.ref give cut seen =
          (r.deliveryReview c cut seen).map (fun _ => .damagesChosen) ∧ ¬ r.MayObtain c give cut seen) := by
  intro f pos
  have clock := full.2.2.2.2.1
  have horizon := full.2.2.2.2.2
  have breach := congrArg Damages.Breach.ref basis.liable
  have valid : FullDamagesFiles.full f cut seen := by
    dsimp only [f,lossFile]
    split <;> exact full
  have same : f.ref = c.matter.file.ref := by
    dsimp only [f,lossFile]
    split <;> rfl
  have facts :
      (rosterResult r cut seen c.matter.file.ref =
        (Damages.PenaltyRecovery.award f c.matter.breach c.matter.sanction c.matter.lossRule
          (c.matter.lossChoices.getD ⟨c.matter.file.completeThrough,[]⟩) cut seen Prod.mk).mapError Issue.damages) ∧
      (c.damagesInstead.isSome = true →
        r.assess c.matter.file.ref give cut seen =
          (r.deliveryReview c cut seen).map (fun _ => .damagesChosen) ∧ ¬ r.MayObtain c give cut seen) := by
    cases route with
    | plain choice heads payments =>
      have file : f = c.matter.file := by simp [f,lossFile,choice,heads,List.isEmpty]
      rw [file]
      exact ⟨r.money_independent c cut seen Prod.mk entry debtor clock complete horizon breach
        basis.contract basis.duty choice heads payments,by simp [choice]⟩
    | excluded e =>
      have file : f = c.independentFile c.matter.file.ref := by simp [f,lossFile,e.choice,e.marked]
      rw [file]
      exact ⟨r.money_without_value c cut seen Prod.mk entry debtor clock complete horizon breach
        basis.contract basis.duty e.choice e.marked e.heads e.pending e.retained e.unpaid,by simp [e.choice]⟩
    | chosen e =>
      have file : f = c.matter.file := by simp [f,lossFile,e.elected]
      rw [file]
      obtain ⟨decision,excluded,read⟩ := r.elected_reviewed c give e.act cut seen e.effective e.proof Prod.mk
        clock complete entry debtor (check (by simp [e.elected])) breach basis.contract basis.duty e.parties e.action
        e.content e.pending e.occurred e.due e.applies horizon e.heads e.elected e.timely e.afterBreach e.dated e.known
      exact ⟨read,fun _ => ⟨decision,excluded⟩⟩
  obtain ⟨o,w,read⟩ := selected_file_outcome r c f cut seen same valid basis.liable basis.terms facts.1
  have eq : o = pos := (FullDamagesFiles.witness_exact (A := K × Nat) ⟨f,cut,seen,()⟩ valid o).mp w
  subst o
  exact ⟨w,read,facts.2⟩

abbrev LossLedger (K P : Type) := Damages.Ref K P → Option (FullDamagesFiles.Position K)

def rosterLedger (a : Assessment (Roster K P A) Unit) : LossLedger K P :=
  fun ref => match a.history.claimRecords ref with
    | [] => none
    | [c] => some (FullDamagesFiles.position (lossFile c) a.cut a.knownThrough)
    | _ => some (.error .scope)

private def lossPart (c : Claim K P A) : Family.Part (Roster K P A) Unit (LossLedger K P) :=
  { Family.part (FullDamagesFiles.model K P (K × Nat)) ⟨fun _ => lossFile c,id⟩
      (fun ledger => (ledger c.matter.file.ref).getD (.error .scope)) with
    applies := fun a => c ∈ a.history.claims ∧ c.thing = a.history.thing }

def rosterDomain (give : Right → K → Option A) (a : Assessment (Roster K P A) Unit) : Prop :=
  let r := a.history
  r.completeThrough.before a.cut = false ∧
  ∀ c ∈ r.claims, c.thing = r.thing →
    r.claimRecords c.matter.file.ref = [c] ∧ c.matter.file.ref.debtor = r.debtor ∧
    ClaimBasis c ∧ FileBasis c give a.cut a.knownThrough ∧
    FullDamagesFiles.full c.matter.file a.cut a.knownThrough ∧
    (c.damagesInstead.isSome = true → r.unfulfilledForMoney c a.cut a.knownThrough)

def ledgerAgrees (give : Right → K → Option A) (a : Assessment (Roster K P A) Unit)
    (ledger : LossLedger K P) : Prop :=
  let r := a.history
  (∀ ref, ledger ref = none ↔ r.claimRecords ref = []) ∧
  ∀ c ∈ r.claims, c.thing = r.thing →
    ∃ pos, ledger c.matter.file.ref = some pos ∧
      rosterResult r a.cut a.knownThrough c.matter.file.ref =
        (pos.map (FullDamagesFiles.payment (lossFile c) Prod.mk)).mapError Issue.damages ∧
      (c.damagesInstead.isSome = true →
        r.assess c.matter.file.ref give a.cut a.knownThrough =
          (r.deliveryReview c a.cut a.knownThrough).map (fun _ => .damagesChosen) ∧
        ¬ r.MayObtain c give a.cut a.knownThrough)

def allLosses {P : Type} [DecidableEq P] (give : Right → K → Option A) :=
  Family.model (lossPart (P := P)) (rosterDomain give) (ledgerAgrees give)

theorem roster_ledger_witness (give : Right → K → Option A) (a : Assessment (Roster K P A) Unit)
    (valid : rosterDomain give a) :
    Composition.Witness (allLosses (P := P) give) a (rosterLedger a) := by
  obtain ⟨complete,each⟩ := valid
  have row (c) (mem : c ∈ a.history.claims) (thing : c.thing = a.history.thing) := by
    obtain ⟨entry,debtor,basis,route,full,check⟩ := each c mem thing
    exact loss_file_agrees a.history c give a.cut a.knownThrough basis route full complete
      entry debtor check
  have read (c) (mem : c ∈ a.history.claims) (thing : c.thing = a.history.thing) :
      rosterLedger a c.matter.file.ref = some (FullDamagesFiles.position (lossFile c) a.cut a.knownThrough) := by
    simp [rosterLedger,(each c mem thing).1]
  apply (Family.witness_iff ..).mpr
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro ref
    unfold rosterLedger
    cases a.history.claimRecords ref with
    | nil => simp
    | cons c tail => cases tail <;> simp
  · intro c mem thing
    exact ⟨_,read c mem thing,(row c mem thing).2⟩
  · rintro c ⟨mem,thing⟩
    change Composition.Witness (FullDamagesFiles.model K P (K × Nat))
      ⟨lossFile c,a.cut,a.knownThrough,()⟩ ((rosterLedger a c.matter.file.ref).getD (.error .scope))
    rw [read c mem thing]
    exact (row c mem thing).1

theorem all_losses_realizable (give : Right → K → Option A) :
    JointlyRealizable (allLosses (P := P) give) :=
  fun a valid => ⟨rosterLedger a,roster_ledger_witness give a valid⟩

theorem roster_ledger_exact (give : Right → K → Option A) (a : Assessment (Roster K P A) Unit)
    (valid : rosterDomain give a) (ledger : LossLedger K P) :
    Composition.Witness (allLosses (P := P) give) a ledger ↔ ledger = rosterLedger a := by
  constructor
  · intro w
    obtain ⟨⟨absent,rows⟩,localRows⟩ := (Family.witness_iff ..).mp w
    funext ref
    cases records : a.history.claimRecords ref with
    | nil => exact ((absent ref).mpr records).trans (by simp [rosterLedger,records])
    | cons c tail =>
      have inside : c ∈ a.history.claimRecords ref := records ▸ List.Mem.head _
      have mem := List.mem_filter.mp inside
      have both : c.thing = a.history.thing ∧ c.matter.file.ref = ref := by simpa using mem.2
      obtain ⟨thing,same⟩ := both
      subst ref
      obtain ⟨pos,read,_⟩ := rows c mem.1 thing
      have unique := (valid.2 c mem.1 thing).1
      have localRow := (localRows c ⟨mem.1,thing⟩).1
      change FullDamagesFiles.consistent (lossFile c) a.cut a.knownThrough
        ((ledger c.matter.file.ref).getD (.error .scope)) at localRow
      rw [read] at localRow
      have eq : pos = _ := (FullDamagesFiles.consistent_iff ..).mp localRow
      rw [read,eq]
      simp [rosterLedger,unique]
  · rintro rfl
    exact roster_ledger_witness give a valid

/-- Ошибка общей проверки сохраняется в решении о вещи со своим
основанием, независимо от результата денежной ведомости. -/
theorem elected_review_error_iff (give : Right → K → Option A) (a : Assessment (Roster K P A) Unit)
    (valid : rosterDomain give a) (c : Claim K P A) (mem : c ∈ a.history.claims)
    (thing : c.thing = a.history.thing) (chosen : c.damagesInstead.isSome = true) (e : Issue K) :
    a.history.assess c.matter.file.ref give a.cut a.knownThrough = .error e ↔
      a.history.deliveryReview c a.cut a.knownThrough = .error e := by
  obtain ⟨_,_,_,decision⟩ := (roster_ledger_witness give a valid).1.1.2 c mem thing
  rw [(decision chosen).1]
  cases a.history.deliveryReview c a.cut a.knownThrough <;> simp [Except.map]

theorem roster_gap_exact (give : Right → K → Option A) (a : Assessment (Roster K P A) Unit)
    (valid : rosterDomain give a) (c : Claim K P A) (mem : c ∈ a.history.claims)
    (thing : c.thing = a.history.thing) :
    (allLosses (P := P) give).gap a ⟨c,Prod.mk⟩ ↔
      ∃ e, rosterLedger a c.matter.file.ref = some (.error e) := by
  change ((_ ∧ _) ∧ ∃ e, FullDamagesFiles.position (lossFile c) a.cut a.knownThrough = .error e) ↔ _
  simp [rosterLedger,(valid.2 c mem thing).1,mem,thing]

/-- При изменении истории достаточно повторно проверить исполнение по
требованиям с выбором замещения. Решения о самой вещи могут измениться. -/
theorem losses_after_review (give : Right → K → Option A) (a : Assessment (Roster K P A) Unit)
    (valid : rosterDomain give a)
    (initial : Holding K P) (changes : List (Change K P))
    (checked : ∀ c ∈ a.history.claims, c.thing = a.history.thing → c.damagesInstead.isSome = true →
      ({a.history with initial,changes} : Roster K P A).unfulfilledForMoney c a.cut a.knownThrough) :
    let b := {a with history := {a.history with initial,changes}}
    rosterDomain give b ∧
      (∀ ledger, Composition.Witness (allLosses (P := P) give) a ledger ↔
        Composition.Witness (allLosses (P := P) give) b ledger) ∧
      ∀ c ∈ a.history.claims, c.thing = a.history.thing →
        rosterResult a.history a.cut a.knownThrough c.matter.file.ref =
          rosterResult b.history b.cut b.knownThrough c.matter.file.ref := by
  intro b
  have admissible : rosterDomain give b := by
    refine ⟨valid.1,?_⟩
    intro c mem thing
    obtain ⟨key,debtor,basis,route,full,_⟩ := valid.2 c mem thing
    exact ⟨key,debtor,basis,route,full,checked c mem thing⟩
  refine ⟨admissible,?_,?_⟩
  · intro ledger
    rw [roster_ledger_exact give a valid,roster_ledger_exact give b admissible]
    rfl
  · intro c mem thing
    obtain ⟨x,hx,first,_⟩ := (roster_ledger_witness give a valid).1.1.2 c mem thing
    obtain ⟨y,hy,second,_⟩ := (roster_ledger_witness give b admissible).1.1.2 c mem thing
    have eq : x = y := Option.some.inj (hx.symm.trans hy)
    exact first.trans (eq.symm ▸ second.symm)

/-- Когда по этой вещи нет волеизъявлений о замещении, изменение истории
владения сохраняет допустимость расчёта и все его денежные результаты. -/
theorem losses_after_changes (give : Right → K → Option A) (a : Assessment (Roster K P A) Unit)
    (valid : rosterDomain give a)
    (noneChosen : ∀ c ∈ a.history.claims, c.thing = a.history.thing → c.damagesInstead = none)
    (initial : Holding K P) (changes : List (Change K P)) :
    let b := {a with history := {a.history with initial,changes}}
    rosterDomain give b ∧
      (∀ ledger, Composition.Witness (allLosses (P := P) give) a ledger ↔
        Composition.Witness (allLosses (P := P) give) b ledger) ∧
      ∀ c ∈ a.history.claims, c.thing = a.history.thing →
        rosterResult a.history a.cut a.knownThrough c.matter.file.ref =
          rosterResult b.history b.cut b.knownThrough c.matter.file.ref := by
  apply losses_after_review give a valid initial changes
  intro c mem thing
  simp [noneChosen c mem thing]

/-- Первая ошибка относится к выбору файла, вторая к оценке потерь.
Отсутствие требования обозначается отдельно, на уровне ведомости. -/
abbrev ReviewedRow (K : Type) := Except (Issue K) (FullDamagesFiles.Position K)
abbrev ReviewedLedger (K P : Type) := Damages.Ref K P → Option (ReviewedRow K)

def reviewedFile (a : Assessment (Roster K P A) Unit) (c : Claim K P A) :=
  if c.damagesInstead.isSome then a.history.electedFile c a.cut a.knownThrough
  else .ok (lossFile c)

def reviewedDomain (give : Right → K → Option A) (a : Assessment (Roster K P A) Unit) : Prop :=
  a.history.completeThrough.before a.cut = false ∧
  ∀ c ∈ a.history.claims, c.thing = a.history.thing →
    a.history.claimRecords c.matter.file.ref = [c] ∧ c.matter.file.ref.debtor = a.history.debtor ∧
    ClaimBasis c ∧ FileBasis c give a.cut a.knownThrough ∧
    FullDamagesFiles.full c.matter.file a.cut a.knownThrough

def reviewedRow (a : Assessment (Roster K P A) Unit) (c : Claim K P A) : ReviewedRow K :=
  (reviewedFile a c).map fun f => FullDamagesFiles.position f a.cut a.knownThrough

def reviewedLedger (a : Assessment (Roster K P A) Unit) : ReviewedLedger K P :=
  fun ref => match a.history.claimRecords ref with
    | [] => none
    | [c] => some (reviewedRow a c)
    | _ => some (.error .scope)

def reviewedPayment (c : Claim K P A) (row : ReviewedRow K) :=
  row.bind fun pos => (pos.map (FullDamagesFiles.payment c.matter.file Prod.mk)).mapError Issue.damages

theorem reviewed_agrees (give : Right → K → Option A) (a : Assessment (Roster K P A) Unit)
    (valid : reviewedDomain give a) (c : Claim K P A) (mem : c ∈ a.history.claims)
    (thing : c.thing = a.history.thing) :
    rosterResult a.history a.cut a.knownThrough c.matter.file.ref = reviewedPayment c (reviewedRow a c) ∧
    (c.damagesInstead.isSome = true →
      a.history.assess c.matter.file.ref give a.cut a.knownThrough =
        a.history.electedDecision c a.cut a.knownThrough ∧
      ¬ a.history.MayObtain c give a.cut a.knownThrough) := by
  obtain ⟨entry,debtor,basis,route,full⟩ := valid.2 c mem thing
  by_cases chosen : c.damagesInstead.isSome = true
  · have e : Nonempty (ChosenValue c give a.cut a.knownThrough) := by
      cases route with
      | plain h _ _ => simp [h] at chosen
      | excluded ex => simp [ex.choice] at chosen
      | chosen e => exact ⟨e⟩
    obtain ⟨e⟩ := e
    obtain ⟨decision,excluded,read⟩ := a.history.elected_outcomes c give e.act a.cut a.knownThrough
      e.effective e.proof Prod.mk full.2.2.2.2.1 valid.1 entry debtor (congrArg Damages.Breach.ref basis.liable)
      basis.contract basis.duty e.parties e.action e.content e.pending e.occurred e.due e.applies
      full.2.2.2.2.2 e.heads e.elected e.timely e.afterBreach e.dated e.known
    refine ⟨?_,fun _ => ⟨decision,excluded⟩⟩
    simp only [reviewedRow,reviewedFile,chosen,if_true]
    cases file : a.history.electedFile c a.cut a.knownThrough with
    | error err => rw [file] at read; exact read
    | ok f =>
      rw [file] at read
      have source := a.history.electedFile_source c a.cut a.knownThrough f file
      have same : f.ref = c.matter.file.ref := by rcases source with rfl | rfl <;> rfl
      have validFile : FullDamagesFiles.full f a.cut a.knownThrough := by
        rcases source with rfl | rfl <;> exact full
      obtain ⟨pos,w,eq⟩ := selected_file_outcome a.history c f a.cut a.knownThrough same validFile
        basis.liable basis.terms read
      rw [(FullDamagesFiles.witness_exact (A := K × Nat) ⟨f,a.cut,a.knownThrough,()⟩ validFile pos).mp w] at eq
      rcases source with rfl | rfl <;> exact eq
  · obtain ⟨_,eq,_⟩ := loss_file_agrees a.history c give a.cut a.knownThrough basis route full valid.1
      entry debtor (fun h => False.elim (chosen h))
    refine ⟨?_,fun h => False.elim (chosen h)⟩
    simp only [reviewedRow,reviewedFile,if_neg chosen]
    unfold lossFile at *
    split <;> rename_i h <;> simp only [h,if_true,if_false] at eq <;> exact eq

def reviewedConsistent (a : Assessment (Roster K P A) Unit) (c : Claim K P A)
    (row : ReviewedRow K) : Prop :=
  match reviewedFile a c, row with
  | .error e, .error e' => e' = e
  | .ok f, .ok pos => FullDamagesFiles.consistent f a.cut a.knownThrough pos
  | _, _ => False

theorem reviewed_consistent_iff (a : Assessment (Roster K P A) Unit) (c : Claim K P A)
    (row : ReviewedRow K) : reviewedConsistent a c row ↔ row = reviewedRow a c := by
  cases h : reviewedFile a c <;> cases row <;>
    simp [reviewedConsistent,reviewedRow,h,Except.map,FullDamagesFiles.consistent_iff]

def reviewedModel {P : Type} [DecidableEq P] (give : Right → K → Option A) :
    Model (Roster K P A) Unit Unit (Claim K P A)
      (Except (Issue K) (Damages.Award P (K × Nat))) (ReviewedLedger K P) where
  admissible := reviewedDomain give
  possible a ledger :=
    (∀ ref, ledger ref = none ↔ a.history.claimRecords ref = []) ∧
    ∀ c ∈ a.history.claims, c.thing = a.history.thing →
      (∃ row, ledger c.matter.file.ref = some row ∧ reviewedConsistent a c row) ∧
      (c.damagesInstead.isSome = true →
        a.history.assess c.matter.file.ref give a.cut a.knownThrough =
          a.history.electedDecision c a.cut a.knownThrough ∧
        ¬ a.history.MayObtain c give a.cut a.knownThrough)
  derives a _ c result := c ∈ a.history.claims ∧ c.thing = a.history.thing ∧
    result = rosterResult a.history a.cut a.knownThrough c.matter.file.ref
  satisfies ledger c result := ∃ row, ledger c.matter.file.ref = some row ∧ result = reviewedPayment c row
  gap a c := c ∈ a.history.claims ∧ c.thing = a.history.thing ∧
    ((∃ e, reviewedFile a c = .error e) ∨ ∃ f e, reviewedFile a c = .ok f ∧
      FullDamagesFiles.position f a.cut a.knownThrough = .error e)

theorem reviewed_exact (give : Right → K → Option A) (a : Assessment (Roster K P A) Unit)
    (valid : reviewedDomain give a) (ledger : ReviewedLedger K P) :
    Composition.Witness (reviewedModel (P := P) give) a ledger ↔ ledger = reviewedLedger a := by
  constructor
  · rintro ⟨⟨absent,rows⟩,_⟩
    funext ref
    cases records : a.history.claimRecords ref with
    | nil => exact ((absent ref).mpr records).trans (by simp [reviewedLedger,records])
    | cons c tail =>
      have inside : c ∈ a.history.claimRecords ref := records ▸ List.Mem.head _
      have mem := List.mem_filter.mp inside
      have both : c.thing = a.history.thing ∧ c.matter.file.ref = ref := by simpa using mem.2
      obtain ⟨thing,same⟩ := both
      subst ref
      obtain ⟨⟨row,read,w⟩,_⟩ := rows c mem.1 thing
      rw [read,(reviewed_consistent_iff ..).mp w]
      simp [reviewedLedger,(valid.2 c mem.1 thing).1]
  · rintro rfl
    have read (c) (mem : c ∈ a.history.claims) (thing : c.thing = a.history.thing) :
        reviewedLedger a c.matter.file.ref = some (reviewedRow a c) := by
      simp [reviewedLedger,(valid.2 c mem thing).1]
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro ref
      unfold reviewedLedger
      cases a.history.claimRecords ref with
      | nil => simp
      | cons c tail => cases tail <;> simp
    · intro c mem thing
      exact ⟨⟨_,read c mem thing,(reviewed_consistent_iff ..).mpr rfl⟩,
        (reviewed_agrees give a valid c mem thing).2⟩
    · rintro _ c _ ⟨mem,thing,rfl⟩
      exact ⟨_,read c mem thing,(reviewed_agrees give a valid c mem thing).1⟩

theorem reviewed_realizable (give : Right → K → Option A) :
    JointlyRealizable (reviewedModel (P := P) give) :=
  fun a valid => ⟨_,(reviewed_exact give a valid _).mpr rfl⟩

theorem reviewed_gap_iff (give : Right → K → Option A) (a : Assessment (Roster K P A) Unit)
    (valid : reviewedDomain give a) (c : Claim K P A) (mem : c ∈ a.history.claims)
    (thing : c.thing = a.history.thing) :
    (reviewedModel (P := P) give).gap a c ↔
      ∃ e, rosterResult a.history a.cut a.knownThrough c.matter.file.ref = .error e := by
  rw [(reviewed_agrees give a valid c mem thing).1]
  cases file : reviewedFile a c with
  | error e => simp [reviewedModel,mem,thing,file,reviewedPayment,reviewedRow,Except.map,Except.bind]
  | ok f =>
    cases pos : FullDamagesFiles.position f a.cut a.knownThrough <;>
      simp [reviewedModel,mem,thing,file,pos,reviewedPayment,reviewedRow,Except.map,Except.bind,Except.mapError]

theorem reviewed_extends (give : Right → K → Option A) (a : Assessment (Roster K P A) Unit)
    (valid : rosterDomain give a) :
    reviewedDomain give a ∧
      ∀ ref, reviewedLedger a ref = (rosterLedger a ref).map Except.ok := by
  constructor
  · refine ⟨valid.1,?_⟩
    intro c mem thing
    obtain ⟨entry,debtor,basis,route,full,_⟩ := valid.2 c mem thing
    exact ⟨entry,debtor,basis,route,full⟩
  · intro ref
    cases records : a.history.claimRecords ref with
    | nil => simp [reviewedLedger,rosterLedger,records]
    | cons c tail =>
      have inside : c ∈ a.history.claimRecords ref := records ▸ List.Mem.head _
      have mem := List.mem_filter.mp inside
      have both : c.thing = a.history.thing ∧ c.matter.file.ref = ref := by simpa using mem.2
      obtain ⟨thing,same⟩ := both
      subst ref
      obtain ⟨entry,_,_,_,_,check⟩ := valid.2 c mem.1 thing
      have file : reviewedFile a c = .ok (lossFile c) := by
        unfold reviewedFile
        split
        · rename_i chosen
          obtain ⟨_,_,credit,different⟩ := check chosen
          have none : c.damagesInstead.isNone = false := by
            cases h : c.damagesInstead <;> simp_all only [Option.isSome,Option.isNone,Bool.false_eq_true]
          simp [Roster.electedFile,credit,different,lossFile,none,pure,Except.pure,bind,Except.bind]
        · rfl
      simp [reviewedLedger,rosterLedger,entry,reviewedRow,file,Except.map]

/-- Если выбор файла завершился, строка общей ведомости даёт свидетеля
полного возмещения при любом способе записи денежного предоставления. -/
theorem reviewed_file_witness (give : Right → K → Option A) (a : Assessment (Roster K P A) Unit)
    (valid : reviewedDomain give a) (ledger : ReviewedLedger K P)
    (joint : Composition.Witness (reviewedModel give) a ledger)
    (c : Claim K P A) (mem : c ∈ a.history.claims) (thing : c.thing = a.history.thing)
    (f : Damages.File K P) (selected : reviewedFile a c = .ok f) :
    ∃ pos, ledger c.matter.file.ref = some (.ok pos) ∧
      ∀ B : Type, Composition.Witness (FullDamagesFiles.model K P B) ⟨f,a.cut,a.knownThrough,()⟩ pos := by
  obtain ⟨entry,_,_,_,full⟩ := valid.2 c mem thing
  have source : f = c.matter.file ∨ f = c.independentFile c.matter.file.ref := by
    unfold reviewedFile at selected
    split at selected
    · exact a.history.electedFile_source c a.cut a.knownThrough f selected
    · rw [← Except.ok.inj selected]
      unfold lossFile
      split <;> simp
  have admissible : FullDamagesFiles.full f a.cut a.knownThrough := by
    rcases source with rfl | rfl <;> exact full
  rw [(reviewed_exact give a valid ledger).mp joint]
  refine ⟨FullDamagesFiles.position f a.cut a.knownThrough,?_,?_⟩
  · simp [reviewedLedger,entry,reviewedRow,selected,Except.map]
  · intro B
    exact (FullDamagesFiles.witness_exact (A := B) ⟨f,a.cut,a.knownThrough,()⟩ admissible _).mpr rfl

namespace LateSale
open IndividualDeliveryExamples
private def give := lateSalePair.1
private def first := lateSalePair.2.2.1
private def second := lateSalePair.2.2.2
private def sample (day : Nat) : Assessment (Roster String String (SaleAct String)) Unit :=
  ⟨lateSalePair.2.1,⟨20,12⟩,⟨day,12⟩,()⟩

private theorem valid (day : Nat) (days : day = 24 ∨ day = 25) :
    reviewedDomain give (sample day) := by
  refine ⟨rfl,?_⟩
  intro c mem _
  change c ∈ [first,second] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl <;> rcases days with rfl | rfl <;>
    exact ⟨rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,
      .chosen ⟨⟨rfl,rfl⟩,.transferOwnership "станок № 78",rfl,rfl,rfl,rfl,by decide,rfl,rfl,
        ⟨18,12⟩,⟨18,12⟩,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

private def sumFor (ledger : ReviewedLedger String String) (c : Claim String String (SaleAct String)) :=
  (ledger c.matter.file.ref).map fun row => (reviewedPayment c row).map (fun award => award.damages)

theorem both_buyers (before after : ReviewedLedger String String)
    (early : Composition.Witness (reviewedModel give) (sample 24) before)
    (late : Composition.Witness (reviewedModel give) (sample 25) after) :
    sumFor before first = some (.ok 4900) ∧ sumFor after first = some (.ok 4900) ∧
    before second.matter.file.ref = some (.error (.proof "станок № 78")) ∧
    sumFor after second = some (.ok 900) := by
  rw [(reviewed_exact give _ (valid 24 (.inl rfl)) _).mp early,
      (reviewed_exact give _ (valid 25 (.inr rfl)) _).mp late]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem both_dates (day : Nat) (days : day = 24 ∨ day = 25) :
    ∃ ledger, Composition.Witness (reviewedModel give) (sample day) ledger :=
  reviewed_realizable give _ (valid day days)

end LateSale
end Obligations.Audit.DeliveryParagraphs
