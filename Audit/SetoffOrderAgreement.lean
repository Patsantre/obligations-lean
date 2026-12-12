import Obligations.Setoff

namespace Obligations.Audit.SetoffOrderAgreement
open Setoff Discharge
open Surety (Moment)

/-- Из оставшегося расписания выбирается следующий этап. Для него можно
пропустить только этапы других заявлений с тем же моментом решения. -/
inductive Pick : List (Stage P) → Stage P → List (Stage P) → Prop
  | head (x xs) : Pick (x :: xs) x xs
  | later {y ys x rest} (selected : Pick ys x rest)
      (time : x.decision = y.decision) (distinct : x.notice.id ≠ y.notice.id) :
      Pick (y :: ys) x (y :: rest)

inductive StageOrder : List (Stage P) → List (Stage P) → Prop
  | nil : StageOrder [] []
  | next {xs x rest ordered} (pick : Pick xs x rest) (tail : StageOrder rest ordered) :
      StageOrder xs (x :: ordered)

theorem original_order (xs : List (Stage P)) : StageOrder xs xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .next (.head x xs) ih

/-- В каждый момент решения рассматриваются этапы только одного заявления. -/
def Uncontested (xs : List (Stage P)) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, x.decision = y.decision → x.notice.id = y.notice.id

def uncontested (xs : List (Stage P)) : Bool :=
  xs.all fun x => xs.all fun y => decide (x.decision = y.decision → x.notice.id = y.notice.id)

theorem uncontested_iff (xs : List (Stage P)) :
    uncontested xs = true ↔ Uncontested xs := by
  simp only [uncontested,Uncontested,List.all_eq_true,decide_eq_true_eq]

private theorem Pick.member {xs rest : List (Stage P)} {x : Stage P} (h : Pick xs x rest) : x ∈ xs := by
  induction h with
  | head => exact .head _
  | later _ _ _ ih => exact .tail _ ih

private theorem Pick.forced {xs rest : List (Stage P)} {x : Stage P} (h : Pick xs x rest)
    (clear : Uncontested xs) : xs = x :: rest := by
  cases h with
  | head => rfl
  | later sel time distinct =>
    exact False.elim (distinct (clear _ (.tail _ sel.member) _ (.head _) time))

theorem uncontested_order {xs ys : List (Stage P)} (allowed : StageOrder xs ys)
    (clear : Uncontested xs) : xs = ys := by
  induction allowed with
  | nil => rfl
  | next pick _ ih =>
    cases pick.forced clear
    exact congrArg (_ :: ·) (ih (fun a ha b hb => clear a (.tail _ ha) b (.tail _ hb)))

private theorem Pick.dates {xs rest : List (Stage P)} {x : Stage P} (pick : Pick xs x rest) :
    xs.map Stage.decision = x.decision :: rest.map Stage.decision := by
  induction pick with
  | head => rfl
  | later _ time _ ih => simp only [List.map_cons,ih,time]

private theorem Pick.notice {xs rest : List (Stage P)} {x : Stage P} (pick : Pick xs x rest) (id : String) :
    xs.filter (fun s => s.notice.id == id) = (x :: rest).filter (fun s => s.notice.id == id) := by
  induction pick with
  | head => rfl
  | @later y ys x rest _ _ distinct ih =>
    cases a : x.notice.id == id <;> cases b : y.notice.id == id <;>
      simp only [List.filter,a,b] at ih ⊢
    · exact ih
    · exact congrArg (y :: ·) ih
    · exact ih
    · exact False.elim (distinct (((beq_iff_eq _ _).mp a).trans ((beq_iff_eq _ _).mp b).symm))

/-- Перестановка сохраняет последовательность моментов и полный список
этапов каждого заявления, включая одинаковые этапы. -/
theorem order_preserves_stages {xs ys : List (Stage P)} (order : StageOrder xs ys) :
    xs.map Stage.decision = ys.map Stage.decision ∧
    ∀ id : String, xs.filter (fun s => s.notice.id == id) = ys.filter (fun s => s.notice.id == id) := by
  induction order with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | @next xs x rest ordered pick _ ih =>
    refine ⟨pick.dates.trans (congrArg (x.decision :: ·) ih.1),?_⟩
    intro id
    rw [pick.notice id]
    cases hit : x.notice.id == id <;> simp [List.filter,hit,ih.2 id]

private def choices : List (Stage P) → List (Stage P × List (Stage P))
  | [] => []
  | y :: ys => (y,ys) :: (((choices ys).filter fun z =>
      z.1.decision == y.decision && z.1.notice.id != y.notice.id).map fun z => (z.1,y :: z.2))

private theorem choices_iff (xs : List (Stage P)) (x : Stage P) (rest : List (Stage P)) :
    (x,rest) ∈ choices xs ↔ Pick xs x rest := by
  induction xs generalizing x rest with
  | nil => constructor <;> intro h <;> cases h
  | cons y ys ih =>
    constructor
    · intro h
      rcases List.mem_cons.mp h with eq | tail
      · cases eq; exact .head _ _
      · obtain ⟨⟨z,zs⟩,mem,eq⟩ := List.mem_map.mp tail
        obtain ⟨choice,pass⟩ := List.mem_filter.mp mem
        cases eq
        simp at pass
        exact .later ((ih _ _).mp choice) pass.1 pass.2
    · intro h
      cases h with
      | head => exact .head _
      | later pick time distinct =>
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,List.mem_filter.mpr
          ⟨(ih _ _).mpr pick,by simp [time,distinct]⟩,rfl⟩)

private theorem pick_size (h : Pick xs x rest) : xs.length = rest.length + 1 := by
  induction h with
  | head => rfl
  | later _ _ _ ih => simp [ih]

/-- Перебор прекращается при первом отличающемся исходе. Предел глубины
равен числу этапов; список всех полных перестановок не хранится. -/
private def visit (test : List (Stage P) → Bool) : Nat → List (Stage P) → List (Stage P) → Bool
  | 0,[],acc => test acc.reverse
  | 0,_ :: _,_ => false
  | n+1,xs,acc => (choices xs).all fun z => visit test n z.2 (z.1 :: acc)

private theorem visit_iff (test : List (Stage P) → Bool) (n : Nat) (xs acc : List (Stage P))
    (size : xs.length = n) :
    visit test n xs acc = true ↔ ∀ ys, StageOrder xs ys → test (acc.reverse ++ ys) = true := by
  induction n generalizing xs acc with
  | zero =>
    cases xs with
    | nil =>
      constructor
      · intro h ys plan
        cases plan with
        | nil => simpa [visit] using h
        | next pick _ => cases pick
      · intro all; simpa [visit] using all [] .nil
    | cons x xs => simp at size
  | succ n ih =>
    simp only [visit,List.all_eq_true]
    constructor
    · intro all ys plan
      cases plan with
      | nil => simp at size
      | @next _ x rest ordered pick tail =>
        have len := pick_size pick
        have child := all (x,rest) ((choices_iff _ _ _).mpr pick)
        have passed := (ih rest (x :: acc) (by omega)).mp child ordered tail
        simpa [List.reverse_cons,List.append_assoc] using passed
    · intro all z mem
      obtain ⟨x,rest⟩ := z
      have pick := (choices_iff _ _ _).mp mem
      have len := pick_size pick
      apply (ih rest (x :: acc) (by omega)).mpr
      intro ordered tail
      simpa [List.reverse_cons,List.append_assoc] using all (x :: ordered) (.next pick tail)

def allStageOrders (stages : List (Stage P)) (test : List (Stage P) → Bool) : Bool :=
  visit test stages.length stages []

theorem allStageOrders_iff (stages : List (Stage P)) (test : List (Stage P) → Bool) :
    allStageOrders stages test = true ↔ ∀ order, StageOrder stages order → test order = true := by
  simpa [allStageOrders] using visit_iff test stages.length stages [] rfl

/-- Свидетель одной допустимой очередности, в которой все запрошенные
показатели одновременно имеют заданные значения. -/
def someStageOrder (stages : List (Stage P)) (test : List (Stage P) → Bool) : Bool :=
  !allStageOrders stages (fun order => !test order)

theorem someStageOrder_iff (stages : List (Stage P)) (test : List (Stage P) → Bool) :
    someStageOrder stages test = true ↔ ∃ order, StageOrder stages order ∧ test order = true := by
  change (!_) = true ↔ _
  rw [Bool.not_eq_true']
  rw [← Bool.not_eq_true,allStageOrders_iff]
  simp [Classical.not_forall]

/-- Проверяет полный набор совместных показателей. Ошибка чтения любого
допустимого порядка исключает положительный результат. -/
def exactOutcomes [DecidableEq V] (stages : List (Stage P)) (read : List (Stage P) → Option V)
    (values : List V) : Bool :=
  allStageOrders stages (fun order => (read order).any (fun v => decide (v ∈ values))) &&
    values.all (fun v => someStageOrder stages (fun order => read order == some v))

theorem exactOutcomes_iff [DecidableEq V] (stages : List (Stage P)) (read : List (Stage P) → Option V)
    (values : List V) :
    exactOutcomes stages read values = true ↔
      (∀ order, StageOrder stages order → ∃ v ∈ values, read order = some v) ∧
      (∀ v ∈ values, ∃ order, StageOrder stages order ∧ read order = some v) := by
  have membership (o : Option V) :
      o.any (fun v => decide (v ∈ values)) = true ↔ ∃ v ∈ values, o = some v := by
    cases o <;> simp [Option.any,eq_comm]
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,e⟩ => e.symm ▸ h⟩
  simp [exactOutcomes,allStageOrders_iff,someStageOrder_iff,List.all_eq_true,membership]

def allOrdersMatch [DecidableEq P] (b : Book String P) (ns : List (Notice P))
    (seen : Moment) (out : Result P) (stages : List (Stage P)) : Bool :=
  allStageOrders stages (stageOrderMatches b ns seen out)

theorem allOrdersMatch_iff [DecidableEq P] (b : Book String P) (ns : List (Notice P))
    (seen : Moment) (out : Result P) (stages : List (Stage P)) :
    allOrdersMatch b ns seen out stages = true ↔
      ∀ order, StageOrder stages order → SameStageOutcome b ns seen out order := by
  unfold allOrdersMatch
  rw [allStageOrders_iff]
  simp [stageOrderMatches_iff]

/-- Независимый аудит успешного результата публичного расчёта по всем
перестановкам этапов разных заявлений с одним моментом решения. -/
def checkEvaluation [DecidableEq P] (b : Book String P) (ns : List (Notice P))
    (seen : Moment) : Except (Damages.Issue String) Bool := do
  let out ← evaluate b ns seen
  let raw ← noticeStages b ns seen
  return allOrdersMatch b ns seen out (byDecision raw)

theorem checkEvaluation_iff [DecidableEq P] (b : Book String P) (ns : List (Notice P))
    (seen : Moment) (out : Result P) (raw : List (Stage P)) (ran : evaluate b ns seen = .ok out)
    (plan : noticeStages b ns seen = .ok raw) :
    checkEvaluation b ns seen = .ok true ↔
      ∀ order, StageOrder (byDecision raw) order → SameStageOutcome b ns seen out order := by
  simp [checkEvaluation,ran,plan,bind,Except.bind,pure,Except.pure,allOrdersMatch_iff]

end Obligations.Audit.SetoffOrderAgreement
