import Audit.ElectionHistory
import Audit.Paragraphs

namespace Obligations.Audit.ElectionDeclaration
open Consistency ChoiceOfPerformance ChoiceConsistency Paragraphs
open Damages Damages.PenaltyRecovery Surety ElectionHistory

/-- Семантика объявления о выборе применяется только когда для данного
правоотношения отдельно установлены альтернативность, круг предоставлений
и полномочие на своевременный выбор. -/
def assessment (agreement : ChoiceOfPerformance.Alternative A) (stage : ChoiceStage A) (actor : Initiative)
    (action : A) (cut known : Moment) : Assessment (Declaration A) Unit :=
  ⟨⟨agreement,stage,actor,action⟩,cut,known,()⟩

theorem registered (A : Type) :
    Specializes (alternative A) (entry ⟨.notion,3⟩).statement ∧
    Specializes (alternative A) (entry ⟨.performance,15⟩).statement :=
  ⟨.typeArg A .direct,.typeArg A .direct⟩

private theorem fixed_exact (agreement : ChoiceOfPerformance.Alternative A) (old new : A) (actor : Initiative)
    (cut known : Moment) (o : Option A) :
    Composition.Witness (alternative A) (assessment agreement (.fixed old) actor new cut known) o ↔
      o = some old := by
  constructor
  · rintro ⟨⟨authorized,_⟩ | ⟨_,eq⟩,_⟩
    · exact authorized.2.elim
    · exact eq
  · rintro rfl
    refine ⟨Or.inr ⟨fun h => h.2,rfl⟩,?_⟩
    intro source _ result claim
    cases source with
    | false => exact claim.2.symm
    | true => cases claim.1

theorem timely_exact (agreement : ChoiceOfPerformance.Alternative A) (action : A) (cut known : Moment) :
    Composition.Witness (alternative A)
        (assessment agreement .awaitingChoice (.choiceBy .creditor) action cut known) (some action) ↔
      agreement.available action ∧ agreement.holder = .creditor := by
  constructor
  · rintro ⟨⟨authorized,_⟩ | ⟨_,eq⟩,_⟩
    · exact ⟨authorized.1,(Initiative.choiceBy.inj authorized.2).symm⟩
    · contradiction
  · rintro ⟨available,holder⟩
    have fixes : Fixes agreement .awaitingChoice (.choiceBy .creditor) (.fixed action) := by
      rw [← holder]; exact .inTime available
    refine ⟨Or.inl ⟨⟨available,congrArg Initiative.choiceBy holder.symm⟩,rfl⟩,?_⟩
    intro source _ result claim
    cases source with
    | true => exact claim.2.symm
    | false => exact (claim.1 fixes).elim

variable [DecidableEq K] [DecidableEq P] [DecidableEq A]

def earliest (x : Choices K P A) (ref : Ref K P) (cut known : Moment) (e : Election K P A) :=
  confirmedAt x ref cut known e ∧ ∀ g, confirmedAt x ref cut known g → g.effective.before e.effective = false

private theorem earliest_agree (x : Choices K P A) (ref : Ref K P) (cut known : Moment)
    (found : x.atTime ref cut known = .ok (some action)) :
    (∃ e, earliest x ref cut known e) ∧ ∀ e, earliest x ref cut known e → e.remedy = action := by
  obtain ⟨_,_,_,f,mem,_,first,ties,_⟩ := (atTime_determined ..).mp found
  have membership (e : Election K P A) :
      e ∈ (x.history.filter (belongs ref cut)).filter (fun v => v.established.atTime known == some true) ↔
        confirmedAt x ref cut known e := by simp [confirmedAt,List.mem_filter,and_assoc]
  refine ⟨⟨f,(membership f).mp mem,fun g hg => first g ((membership g).mpr hg)⟩,?_⟩
  intro e he
  have ef := he.2 f ((membership f).mp mem)
  have fe := first e ((membership e).mpr he.1)
  have same (a b : Moment) (h : a.before b = false) (j : b.before a = false) : a = b := by
    cases a; cases b; simp [Moment.before] at *; congr 1 <;> omega
  exact ties e ((membership e).mpr he.1) (same _ _ fe ef)

/-- Проверка каждого кандидата на первое подтверждённое заявление. Общий
вывод возможен ровно при наличии меры в соглашении и полномочия кредитора. -/
theorem first_declarations_exact (x : Choices K P A) (ref : Ref K P) (cut known : Moment)
    (agreement : ChoiceOfPerformance.Alternative A) (found : x.atTime ref cut known = .ok (some action)) :
    (∀ e, earliest x ref cut known e → Composition.Witness (alternative A)
        (assessment agreement .awaitingChoice (.choiceBy .creditor) e.remedy e.effective known) (some action)) ↔
      agreement.available action ∧ agreement.holder = .creditor := by
  obtain ⟨⟨f,hf⟩,all⟩ := earliest_agree x ref cut known found
  constructor
  · intro yes
    have w := yes f hf
    rw [all f hf] at w
    exact (timely_exact ..).mp w
  · intro valid e he
    rw [all e he]
    exact (timely_exact ..).mpr valid

/-- Срок выбора установлен отдельно от срока исполнения. При совпадении
отметок объявление входит в отведённый период. -/
def stageAt (deadline : Option Moment) (when : Moment) : ChoiceStage A :=
  if deadline.any (fun limit => limit.before when) then .deadlineMissed else .awaitingChoice

theorem deadline_exact (x : Choices K P A) (ref : Ref K P) (cut known : Moment)
    (agreement : ChoiceOfPerformance.Alternative A) (deadline : Option Moment)
    (found : x.atTime ref cut known = .ok (some action)) :
    (∀ e, earliest x ref cut known e → Composition.Witness (alternative A)
        (assessment agreement (stageAt deadline e.effective) (.choiceBy .creditor)
          e.remedy e.effective known) (some action)) ↔
      agreement.available action ∧ agreement.holder = .creditor ∧
        ∀ e, earliest x ref cut known e → deadline.any (fun limit => limit.before e.effective) = false := by
  obtain ⟨⟨f,hf⟩,all⟩ := earliest_agree x ref cut known found
  constructor
  · intro rows
    have inTime (e) (he : earliest x ref cut known e) :
        deadline.any (fun limit => limit.before e.effective) = false := by
      cases late : deadline.any (fun limit => limit.before e.effective) with
      | false => rfl
      | true =>
        have w := (rows e he).1
        simp only [stageAt,late,if_true] at w
        rcases w with ⟨ok,_⟩ | ⟨_,eq⟩
        · have actor := ok.2
          change Initiative.choiceBy .creditor = remedyForMissedChoice agreement.holder at actor
          cases h : agreement.holder <;> simp [h,remedyForMissedChoice] at actor
        · contradiction
    have w := rows f hf
    simp only [stageAt,inTime f hf,Bool.false_eq_true,if_false,all f hf] at w
    have valid := (timely_exact ..).mp w
    exact ⟨valid.1,valid.2,inTime⟩
  · rintro ⟨available,holder,within⟩ e he
    simp only [stageAt,within e he,Bool.false_eq_true,if_false,all e he]
    exact (timely_exact ..).mpr ⟨available,holder⟩

/-- Продолжение после фиксации: каждое последующее объявление проверено
локальной моделью, в том числе если оно предлагает другое предоставление. -/
theorem later_declarations (agreement : ChoiceOfPerformance.Alternative A) (action : A)
    (entries : List (Election K P A)) (known : Moment) :
    ∀ e ∈ entries, ∀ actor, Composition.Witness (alternative A)
      (assessment agreement (.fixed action) actor e.remedy e.effective known) (some action) :=
  fun _ _ _ => (fixed_exact ..).mpr rfl

private def timelyRecord (x : Choices K P A) (ref : Ref K P) (cut known : Moment)
    (deadline : Option Moment) := x.history.any fun e => belongs ref cut e &&
      e.established.atTime known == some true && !deadline.any (fun t => t.before e.effective)

/-- none означает, что журнал не фиксирует выбор. Ошибки доказательств
сохраняются отдельно от расхождения с условиями соглашения. -/
def check (x : Choices K P A) (ref : Ref K P) (cut known : Moment)
    (agreement : ChoiceOfPerformance.Alternative A) [DecidablePred agreement.available]
    (deadline : Option Moment) :=
  (x.atTime ref cut known).map fun found => found.map fun a =>
    decide (agreement.available a) && (agreement.holder == .creditor) && timelyRecord x ref cut known deadline

theorem check_exact (x : Choices K P A) (ref : Ref K P) (cut known : Moment)
    (agreement : ChoiceOfPerformance.Alternative A) [DecidablePred agreement.available]
    (deadline : Option Moment) (found : x.atTime ref cut known = .ok (some action)) :
    check x ref cut known agreement deadline = .ok (some true) ↔
      ∀ e, earliest x ref cut known e → Composition.Witness (alternative A)
        (assessment agreement (stageAt deadline e.effective) (.choiceBy .creditor)
          e.remedy e.effective known) (some action) := by
  rw [deadline_exact x ref cut known agreement deadline found]
  simp only [check,found,Except.map,Option.map,Except.ok.injEq,Option.some.injEq,
    Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  simp only [timelyRecord,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true]
  constructor
  · rintro ⟨p,hp,⟨belongsP,knownP⟩,inTime⟩ f hf
    have le := hf.2 p ⟨hp,belongsP,knownP⟩
    cases deadline with
    | none => rfl
    | some t =>
      have time : t.before p.effective = false := by simpa [Option.any] using inTime
      change t.before f.effective = false
      simp [Moment.before] at *; omega
  · intro all
    obtain ⟨⟨f,hf⟩,_⟩ := earliest_agree x ref cut known found
    exact ⟨f,hf.1.1,⟨hf.1.2.1,hf.1.2.2⟩,by simp [all f hf]⟩

theorem declaration_admissible (x : Choices K P A) (ref : Ref K P) (cut known : Moment)
    (agreement : ChoiceOfPerformance.Alternative A) (deadline : Option Moment)
    (found : x.atTime ref cut known = .ok (some action))
    (he : earliest x ref cut known e) :
    (alternative A).admissible (assessment agreement (stageAt deadline e.effective)
      (.choiceBy .creditor) e.remedy e.effective known) := by
  have clock := ((atTime_determined ..).mp found).1
  have within := he.1.2.1
  simp [belongs] at within
  change known.before e.effective = false
  have cutBound := within.2
  simp [Moment.before] at clock cutBound ⊢
  omega

private def options (holder : Holder) : ChoiceOfPerformance.Alternative Remedy :=
  ⟨fun _ => True,⟨.penalty,.damages,by decide,trivial,trivial⟩,holder⟩

private instance (h : Holder) : DecidablePred (options h).available := fun _ => isTrue trivial

private def sampleRef : Ref Nat Nat := ⟨1,2,3,4,5,⟨1,0⟩⟩
private def sample : Election Nat Nat Remedy :=
  ⟨sampleRef,5,.damages,⟨2,3⟩,.decided true ⟨2,3⟩⟩
private def test (rows : List (Election Nat Nat Remedy)) (h : Holder) (limit : Moment) :=
  check ⟨⟨4,0⟩,rows⟩ sampleRef ⟨4,0⟩ ⟨4,0⟩ (options h) (some limit)

example : test [sample] .creditor ⟨2,3⟩ = .ok (some true) ∧
    test [sample] .creditor ⟨2,2⟩ = .ok (some false) ∧
    test [sample] .debtor ⟨2,3⟩ = .ok (some false) ∧
    test [] .creditor ⟨2,3⟩ = .ok none ∧
    test [sample,{sample with remedy := .penalty}] .creditor ⟨2,3⟩ = .error .conflictingElections := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.ElectionDeclaration
