import Audit.FiniteOutcomes
import Audit.SetoffOrderRealizability
import Obligations.DelayMoney

namespace Obligations.Audit.SetoffInterestHistory
open Consistency Setoff Discharge SetoffOrderRealizability
open Surety (Moment)
private def t (day : Nat) : Moment := ⟨day,0⟩
private def price : Security.Installments String Nat :=
  ⟨"цена",1,2,0,10,[⟨1,10⟩],by decide,[]⟩
private def counter (due : Nat) : Security.Installments String Nat :=
  ⟨"возврат",2,1,0,10,[⟨due,10⟩],by rfl,[]⟩
private def duty (k : String) (d : Security.Installments String Nat) (firstLate : Nat) : Duty String Nat :=
  ⟨{schedule := Delay.Schedule.ofInstallments k "просрочка" d firstLate (t 8)},true⟩
private def book : Book String Nat := {duties := [duty "поставка" price 2,
    duty "аванс А" (counter 3) 4,duty "аванс Б" (counter 5) 6]}
private def notice (id : String) (due priority : Nat) : Notice Nat := {
  id, declarant := 1, recipient := 2, delivery := .received 6, orderInDay := priority,
  active := Claim.ofInstallments ("аванс " ++ id) "рубль" (counter due),
  passive := Claim.ofInstallments "поставка" "рубль" price}
private def rates : Damages.DefaultInterest.Rates String := {
  depositsFrom := 1,keyFrom := 2,ruble := "рубль",year := fun _ => .common,
  deposits := fun _ _ _ => none,keyRate := fun _ => some 3650}
private def account := Damages.DefaultInterest.ofInstallments "поставка" "просрочка" "рубль"
  "ЦФО" price 2 (t 8) rates (fun _ => .liable)

inductive Item where | principal | interest
private abbrev Problem := Damages.DefaultInterest.Issue String
private def observeAt (terms : Damages.DefaultInterest.Account String Nat) (cut : Moment) (r : Result Nat) : Item → Except Problem Nat
  | .principal => (r.remaining (notice "А" 3 0).passive.target cut).mapError .damages
  | .interest => do
    let h ← (r.book.history (notice "А" 3 0).passive.target cut r.asOf).mapError .damages
    let ledger ← h.bindAccount terms
    let accrued ← {ledger with rounding := .agreedHalfUp}.accrued cut r.asOf
    -- Остаток выражен в рублях, точные проценты за период переводим в копейки.
    accrued.exact.quote ⟨100,1,by decide,by decide⟩ .exact |>.mapError (fun _ => .rounding)
private abbrev observe := observeAt account
private def assessment (a b day : Nat) : Assessment (File Nat) Unit :=
  ⟨⟨book,[notice "А" 3 a,notice "Б" 5 b]⟩,t 5,t day,()⟩
private def result (a b day : Nat) : Except Problem (Nat × Nat) := do
  let s := assessment a b day
  let r ← (evaluate book s.history.notices s.knownThrough).mapError .damages
  return (← observe s.cut r .principal,← observe s.cut r .interest)

theorem dated_results :
    result 0 0 5 = .ok (10,4) ∧ result 0 1 8 = .ok (0,1) ∧
    result 1 0 8 = .ok (0,3) ∧ result 0 0 8 = .error (.damages .chronology) := by
  repeat' first | apply And.intro | rfl

private def joint (a b day : Nat) (cs : List Item) :=
  JointlyRealizable (Observed.model (fun s => s = assessment a b day) cs observe Damages.DefaultInterest.Issue.damages)
private theorem criterion (a b day : Nat) (c : Item) (cs : List Item) :
    joint a b day (c::cs) ↔ Observed.check (assessment a b day) (c::cs) observe Damages.DefaultInterest.Issue.damages = true := by
  unfold joint
  rw [Observed.joint_iff_all_checks]
  simp

theorem principal_alone : joint 0 0 8 [.principal] := (criterion ..).mpr rfl

set_option smartUnfolding false in
set_option maxHeartbeats 1500000 in
theorem both_when_ordered : joint 0 1 8 [.principal,.interest] ∧ joint 1 0 8 [.principal,.interest] :=
  ⟨(criterion ..).mpr rfl,(criterion ..).mpr rfl⟩

set_option smartUnfolding false in
set_option maxHeartbeats 1500000 in
theorem interest_requires_order : ¬ joint 0 0 8 [.principal,.interest] := by
  rw [criterion]
  decide

private def priorityKnown (a b : Nat) :=
  let s := assessment a b 8
  (noticeStages s.history.book s.history.notices s.knownThrough).map
    (fun raw => SetoffOrderAgreement.uncontested (byDecision raw))

theorem priority_check : priorityKnown 0 0 = .ok false ∧
    priorityKnown 0 1 = .ok true ∧ priorityKnown 1 0 = .ok true := by
  exact ⟨rfl,rfl,rfl⟩

private def missingRate := {account with rates := {rates with keyRate := fun _ => none}}
private def completeRead (items : List Item) := Observed.check (assessment 0 1 8) items
  (observeAt missingRate) Damages.DefaultInterest.Issue.damages

set_option smartUnfolding false in
set_option maxHeartbeats 1500000 in
/-- Известная очередность не восполняет отсутствие ставки за период. -/
theorem ordered_missing_rate : completeRead [.principal] = true ∧
    completeRead [.principal,.interest] = false := by
  exact ⟨rfl,rfl⟩

/-- Остатки цены и двух встречных требований в рублях и проценты по цене
в копейках, прочитанные из результата одной проводки. -/
private abbrev Figures := Nat × Nat × Nat × Nat

private def figures (r : Result Nat) : Except Problem Figures := do
  let priceLeft ← observe (t 5) r .principal
  let aLeft ← (r.remaining (notice "А" 3 0).active.target (t 5)).mapError .damages
  let bLeft ← (r.remaining (notice "Б" 5 0).active.target (t 5)).mapError .damages
  let interest ← observe (t 5) r .interest
  return (priceLeft,aLeft,bLeft,interest)

private def contestedFile := (assessment 0 0 8).history
private def jointFigures (order : List (Stage Nat)) : Option Figures := do
  let v ← (stageOrderRead book contestedFile.notices (t 8) figures order).toOption
  v.toOption

private def contestedPlan := (noticeStages book contestedFile.notices (t 8)).map byDecision

private def contestedStages := contestedPlan.toOption.getD []
private def contestedValues : List Figures := [(0,0,10,1),(0,10,0,3)]

set_option smartUnfolding false in
set_option maxHeartbeats 3000000 in
private theorem contested_complete :
    SetoffOrderAgreement.exactOutcomes contestedStages jointFigures contestedValues = true := rfl

set_option smartUnfolding false in
set_option maxHeartbeats 3000000 in
/-- Точное множество совместных исходов для нерешённой очередности.
Ни один допустимый порядок не завершается ошибкой. -/
theorem contested_figures_exact :
    ∃ stages, contestedPlan = .ok stages ∧
      (∀ order, SetoffOrderAgreement.StageOrder stages order →
        jointFigures order = some (0,0,10,1) ∨ jointFigures order = some (0,10,0,3)) ∧
      (∀ v, (∃ order, SetoffOrderAgreement.StageOrder stages order ∧ jointFigures order = some v) ↔
        v = (0,0,10,1) ∨ v = (0,10,0,3)) := by
  let stages := contestedStages
  have plan : contestedPlan = .ok stages := rfl
  let values := contestedValues
  have check : SetoffOrderAgreement.exactOutcomes stages jointFigures values = true := contested_complete
  obtain ⟨cover,attained⟩ := (SetoffOrderAgreement.exactOutcomes_iff ..).mp check
  have membership (v : Figures) : v ∈ values ↔ v = (0,0,10,1) ∨ v = (0,10,0,3) := by
    simp [values,contestedValues]
  refine ⟨stages,plan,?_,?_⟩
  · intro order allowed
    obtain ⟨v,hv,eq⟩ := cover order allowed
    rcases (membership v).mp hv with h | h <;> simp [eq,h]
  · intro v
    rw [← membership]
    constructor
    · rintro ⟨order,allowed,read⟩
      obtain ⟨w,hw,eq⟩ := cover order allowed
      exact Option.some.inj (eq.symm.trans read) ▸ hw
    · exact attained v

/-- Любой числовой показатель, вычисленный по четырём суммам общей книги,
имеет единый обоснованный ответ ровно при совпадении в двух исходах. -/
theorem contested_projection_iff (project : Figures → Nat) :
    JointlyRealizable (Observed.model (fun a => a = assessment 0 0 8) [()]
      (fun _ r _ => (figures r).map project) Damages.DefaultInterest.Issue.damages) ↔
      project (0,0,10,1) = project (0,10,0,3) := by
  rw [Observed.joint_iff_all_checks]
  simp only [forall_eq]
  have plan : contestedPlan = .ok contestedStages := by
    obtain ⟨stages,h,_⟩ := contested_figures_exact
    simp [contestedStages,h,Except.toOption]
  have criterion := Observed.check_iff_projections (assessment 0 0 8) () []
    (fun _ r (_ : Unit) => (figures r).map project) Damages.DefaultInterest.Issue.damages
    contestedStages plan jointFigures contestedValues (fun v _ => project v) contested_complete
    (fun order _ v h c _ => by
      rw [Observed.orderValue_map (assessment 0 0 8) (fun _ => figures) (fun v (_ : Unit) => project v)]
      change (jointFigures order).map project = some (project v)
      rw [h]; rfl)
  rw [criterion]
  simp [contestedValues,eq_comm]

/-- Оба встречных долга вместе дают определённый остаток, хотя отдельный
остаток А и проценты по цене по этой истории точно определить нельзя. -/
theorem contested_counter_total :
    let m := fun (f : Figures → Nat) => Observed.model (fun a => a = assessment 0 0 8) [()]
      (fun _ r _ => (figures r).map f) Damages.DefaultInterest.Issue.damages
    JointlyRealizable (m (fun v => v.2.1 + v.2.2.1)) ∧
      ¬ JointlyRealizable (m (fun v => v.2.1)) ∧ ¬ JointlyRealizable (m (fun v => v.2.2.2)) := by
  exact ⟨(contested_projection_iff _).mpr rfl,
    fun h => (by decide : (0 : Nat) ≠ 10) ((contested_projection_iff _).mp h),
    fun h => (by decide : (1 : Nat) ≠ 3) ((contested_projection_iff _).mp h)⟩

/-- Любые дополнительные фактические сведения о той же книге должны
выполняться в одной допустимой очередности. Если это невозможно, достаточно
предъявить не более двух несовместимых в совокупности сведений. -/
theorem contested_conditions {I : Type} (holds : Figures → I → Prop) :
    let fits := fun (order : List (Stage Nat)) (test : Figures → Prop) =>
      SetoffOrderAgreement.StageOrder contestedStages order ∧ ∃ v, jointFigures order = some v ∧ test v
    (¬ ∃ order, fits order (fun v => ∀ i, holds v i)) ↔
      ∃ failed : List I, failed.length ≤ 2 ∧
        ¬ ∃ order, fits order (fun v => ∀ i ∈ failed, holds v i) := by
  obtain ⟨cover,attain⟩ := (SetoffOrderAgreement.exactOutcomes_iff ..).mp contested_complete
  have feasible (test : Figures → Prop) :
      (∃ order, SetoffOrderAgreement.StageOrder contestedStages order ∧
        ∃ v, jointFigures order = some v ∧ test v) ↔ ∃ v ∈ contestedValues, test v := by
    constructor
    · rintro ⟨order,allowed,v,read,ok⟩
      obtain ⟨w,member,rw'⟩ := cover order allowed
      cases Option.some.inj (read.symm.trans rw')
      exact ⟨v,member,ok⟩
    · rintro ⟨v,member,ok⟩
      obtain ⟨order,allowed,read⟩ := attain v member
      exact ⟨order,allowed,v,read,ok⟩
  dsimp only
  constructor
  · intro no
    obtain ⟨failed,small,excludes⟩ := (finite_outcome_conflict contestedValues holds).mp
      (fun h => no ((feasible _).mpr h))
    refine ⟨failed,small,fun h => ?_⟩
    obtain ⟨v,member,ok⟩ := (feasible _).mp h
    obtain ⟨i,hi,bad⟩ := excludes v member
    exact bad (ok i hi)
  · rintro ⟨failed,_,no⟩ ⟨order,h,v,read,all⟩
    exact no ⟨order,h,v,read,fun i _ => all i⟩

/-- Остаток А в ноль рублей и три копейки процентов выполнимы по отдельности.
Ни одна проводка не даёт оба результата вместе. -/
theorem contested_mixed_evidence :
    let aPaid := fun v : Figures => v.2.1 = 0
    let interestThree := fun v : Figures => v.2.2.2 = 3
    let attainable := fun test : Figures → Prop => ∃ order,
      SetoffOrderAgreement.StageOrder contestedStages order ∧ ∃ v, jointFigures order = some v ∧ test v
    attainable aPaid ∧ attainable interestThree ∧ ¬ attainable (fun v => aPaid v ∧ interestThree v) := by
  obtain ⟨cover,attain⟩ := (SetoffOrderAgreement.exactOutcomes_iff ..).mp contested_complete
  obtain ⟨first,hf,rf⟩ := attain (0,0,10,1) (.head _)
  obtain ⟨second,hs,rs⟩ := attain (0,10,0,3) (.tail _ (.head _))
  refine ⟨⟨first,hf,_,rf,rfl⟩,⟨second,hs,_,rs,rfl⟩,?_⟩
  rintro ⟨order,allowed,v,read,zero,three⟩
  obtain ⟨w,hw,eq⟩ := cover order allowed
  cases Option.some.inj (read.symm.trans eq)
  simp [contestedValues] at hw
  rcases hw with rfl | rfl <;> contradiction

end Obligations.Audit.SetoffInterestHistory
