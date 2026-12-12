import Audit.SetoffOrderAgreement
import Obligations.Consistency

namespace Obligations.Audit.SetoffOrderRealizability
open Consistency Setoff Discharge SetoffOrderAgreement
open Surety (Moment)

structure File (P : Type) where
  book : Book String P
  notices : List (Notice P)

private abbrev Reading (P : Type) := Assessment (File P) Unit
private abbrev Issue := Damages.Issue String
variable {P C F E : Type}

namespace Observed

/-- Все показатели одного порядка берутся из одного результата проводки. -/

private def views [DecidableEq P] (a : Reading P) (observe : Moment → Result P → C → Except E F) (xs : List (Stage P)) (liftStage : Issue → E) :=
  (stageOrderRead a.history.book a.history.notices a.knownThrough (observe a.cut) xs).mapError liftStage

private def schedule [DecidableEq P] (a : Reading P) :=
  (noticeStages a.history.book a.history.notices a.knownThrough).map byDecision

/-- В допустимом исходе значения всех требований читаются из одной книги
канонического порядка. Ошибка альтернативной проводки препятствует совместной
реализации, даже если остальные порядки успешны. -/
def model [DecidableEq P] (admit : Reading P → Prop) (claims : List C)
    (observe : Moment → Result P → C → Except E F) (liftStage : Issue → E) :
    Model (File P) Unit (List (Stage P)) C (Except E F) (C → Except E F) where
  admissible := admit
  possible a o := ∃ xs, schedule a = .ok xs ∧ views a observe xs liftStage = .ok o
  derives a order c f := c ∈ claims ∧ ∃ xs, schedule a = .ok xs ∧ StageOrder xs order ∧
    (views a observe order liftStage).bind (fun o => o c) = f
  satisfies o c f := ∃ v, f = .ok v ∧ o c = .ok v
  gap _ _ := False

private def equalValues [DecidableEq F] (a b : Except E F) : Bool :=
  match a,b with
  | .ok v,.ok w => decide (v = w)
  | _,_ => false

private theorem equalValues_iff [DecidableEq F] (a b : Except E F) :
    equalValues a b = true ↔ ∃ v, a = .ok v ∧ b = .ok v := by
  cases a <;> cases b <;> simp [equalValues,eq_comm]

/-- Исполняемый критерий на одном срезе. Выбор показателей задаётся извне,
поэтому можно сравнивать остатки как целых требований, так и отдельных частей. -/
private def checkOrder [DecidableEq P] [DecidableEq F] (a : Reading P) (claims : List C)
    (observe : Moment → Result P → C → Except E F) (liftStage : Issue → E)
    (expected : C → Except E F) (order : List (Stage P)) : Bool :=
  match views a observe order liftStage with
  | .error _ => false
  | .ok v => claims.all (fun c => equalValues (v c) (expected c))

def check [DecidableEq P] [DecidableEq F] (a : Reading P) (claims : List C)
    (observe : Moment → Result P → C → Except E F) (liftStage : Issue → E) : Bool :=
  match schedule a with
  | .error _ => false
  | .ok xs =>
    match views a observe xs liftStage with
    | .error _ => false
    | .ok expected =>
      if uncontested xs then claims.all (fun c => (expected c).isOk)
      else allStageOrders xs (checkOrder a claims observe liftStage expected)

private theorem checked_orders [DecidableEq P] [DecidableEq F] (a : Reading P) (claims : List C)
    (observe : Moment → Result P → C → Except E F) (liftStage : Issue → E)
    {xs : List (Stage P)} {expected : C → Except E F} (plan : schedule a = .ok xs)
    (canon : views a observe xs liftStage = .ok expected) :
    check a claims observe liftStage = true ↔
      ∀ order, StageOrder xs order → checkOrder a claims observe liftStage expected order = true := by
  simp only [check,plan,canon]
  cases h : uncontested xs with
  | false => exact allStageOrders_iff _ _
  | true =>
    have single (order) (allowed : StageOrder xs order) := uncontested_order allowed (uncontested_iff xs |>.mp h)
    have self : (claims.all fun c => (expected c).isOk) =
        checkOrder a claims observe liftStage expected xs := by
      simp only [checkOrder,canon]
      congr 1
      funext c
      cases expected c <;> simp [Except.isOk,Except.toBool,equalValues]
    constructor
    · intro ok order allowed
      cases single order allowed
      exact self ▸ ok
    · intro ok
      exact self.symm ▸ ok xs (original_order xs)

/-- Значение одного показателя после проводки конкретной очередности. -/
def orderValue [DecidableEq P] (a : Reading P) (observe : Moment → Result P → C → Except E F)
    (liftStage : Issue → E) (order : List (Stage P)) (c : C) : Option F :=
  ((views a observe order liftStage).bind (fun o => o c)).toOption

/-- Все проекции используют одну и ту же проводку и одно чтение её результата. -/
theorem orderValue_map [DecidableEq P] (a : Reading P)
    (report : Moment → Result P → Except E V) (project : V → C → F) (liftStage : Issue → E)
    (order : List (Stage P)) (c : C) :
    orderValue a (fun cut r k => (report cut r).map (fun v => project v k)) liftStage order c =
      (((stageOrderRead a.history.book a.history.notices a.knownThrough (report a.cut) order).toOption.bind
        Except.toOption).map (fun v => project v c)) := by
  unfold orderValue views
  rw [stageOrderRead_map _ _ _ (report a.cut) (fun result k => result.map (fun v => project v k))]
  cases stageOrderRead a.history.book a.history.notices a.knownThrough (report a.cut) order with
  | error => rfl
  | ok result => cases result <;> rfl

/-- Когда известен полный список совместных исходов, для единого ответа
на выбранные вопросы необходимо и достаточно совпадения их проекций. -/
theorem check_iff_projections [DecidableEq P] [DecidableEq F] [DecidableEq V]
    (a : Reading P) (c₀ : C) (cs : List C) (observe : Moment → Result P → C → Except E F)
    (liftStage : Issue → E) (stages : List (Stage P))
    (plan : (noticeStages a.history.book a.history.notices a.knownThrough).map byDecision = .ok stages)
    (read : List (Stage P) → Option V) (values : List V) (project : V → C → F)
    (complete : exactOutcomes stages read values = true)
    (link : ∀ order, StageOrder stages order → ∀ v, read order = some v →
      ∀ c ∈ c₀ :: cs, orderValue a observe liftStage order c = some (project v c)) :
    check a (c₀ :: cs) observe liftStage = true ↔
      ∀ v ∈ values, ∀ w ∈ values, ∀ c ∈ c₀ :: cs, project v c = project w c := by
  obtain ⟨cover,attain⟩ := (exactOutcomes_iff ..).mp complete
  have original := original_order stages
  obtain ⟨base,member,readBase⟩ := cover stages original
  have good := link stages original base readBase c₀ (.head _)
  unfold orderValue at good
  cases canon : views a observe stages liftStage with
  | error err => simp [canon,Except.bind,Except.toOption] at good
  | ok expected =>
    rw [checked_orders a (c₀ :: cs) observe liftStage plan canon]
    have atBase (c) (hc : c ∈ c₀ :: cs) : expected c = .ok (project base c) := by
      have h := link stages original base readBase c hc
      unfold orderValue at h
      cases eq : expected c <;> simp [canon,eq,Except.bind,Except.toOption] at h ⊢
      exact h
    have row (order) (allowed : StageOrder stages order) (v) (readV : read order = some v) :
        checkOrder a (c₀ :: cs) observe liftStage expected order = true ↔
          ∀ c ∈ c₀ :: cs, project v c = project base c := by
      have goodV := link order allowed v readV c₀ (.head _)
      unfold orderValue at goodV
      cases run : views a observe order liftStage with
      | error err => simp [run,Except.bind,Except.toOption] at goodV
      | ok actual =>
        simp only [checkOrder,run,List.all_eq_true,equalValues_iff]
        have value (c) (hc : c ∈ c₀ :: cs) : actual c = .ok (project v c) := by
          have h := link order allowed v readV c hc
          unfold orderValue at h
          cases eq : actual c <;> simp [run,eq,Except.bind,Except.toOption] at h ⊢
          exact h
        constructor
        · intro h c hc
          obtain ⟨n,hv,hb⟩ := h c hc
          exact Except.ok.inj ((value c hc).symm.trans (hv.trans (hb.symm.trans (atBase c hc))))
        · intro h c hc
          exact ⟨project base c,h c hc ▸ value c hc,atBase c hc⟩
    constructor
    · intro checks
      have same (v) (hv : v ∈ values) : ∀ c ∈ c₀ :: cs, project v c = project base c := by
        obtain ⟨order,allowed,readV⟩ := attain v hv
        exact (row order allowed v readV).mp (checks order allowed)
      exact fun v hv w hw c hc => (same v hv c hc).trans (same w hw c hc).symm
    · intro compatible order allowed
      obtain ⟨v,hv,readV⟩ := cover order allowed
      exact (row order allowed v readV).mpr (compatible v hv base member)

/-- Непустой набор наблюдений позволяет различить ошибку проводки и
успешную книгу даже при одинаковых суммах всех прочих порядков. -/
theorem check_iff_witness [DecidableEq P] [DecidableEq F] (a : Reading P) (c₀ : C) (cs : List C)
    (observe : Moment → Result P → C → Except E F) (admit : Reading P → Prop) (liftStage : Issue → E) :
    let m := model admit (c₀ :: cs) observe liftStage
    check a (c₀ :: cs) observe liftStage = true ↔
      ∃ o, m.possible a o ∧ ∀ order c f, m.derives a order c f → m.satisfies o c f := by
  dsimp only
  cases plan : schedule a with
  | error err => simp [check,model,plan]
  | ok xs =>
    cases canon : views a observe xs liftStage with
    | error err => simp [check,model,plan,canon]
    | ok expected =>
      rw [checked_orders a (c₀ :: cs) observe liftStage plan canon]
      unfold checkOrder
      constructor
      · intro all
        refine ⟨expected,⟨xs,plan,canon⟩,?_⟩
        intro order c f ⟨mem,other,found,allowed,read⟩
        cases Except.ok.inj (found.symm.trans plan)
        have passed := all order allowed
        cases run : views a observe order liftStage with
        | error err => simp [run] at passed
        | ok v =>
          simp only [run,Except.bind] at read
          rw [run] at passed
          exact read ▸ (equalValues_iff _ _).mp (List.all_eq_true.mp passed c mem)
      · intro ⟨o,⟨other,found,valid⟩,laws⟩
        cases Except.ok.inj (found.symm.trans plan)
        cases Except.ok.inj (valid.symm.trans canon)
        intro order allowed
        cases run : views a observe order liftStage with
        | error err =>
          have fail := laws order c₀ (.error err) ⟨.head _,xs,plan,allowed,by simp [run,Except.bind]⟩
          obtain ⟨_,bad,_⟩ := fail
          cases bad
        | ok v =>
          apply List.all_eq_true.mpr
          intro c mem
          exact (equalValues_iff _ _).mpr (laws order c (v c) ⟨mem,xs,plan,allowed,by simp [run,Except.bind]⟩)

/-- Для книги с определённой очередностью полный перебор эквивалентен
чтению каждого выбранного показателя из результата публичной проводки. -/
theorem check_uncontested_iff [DecidableEq P] [DecidableEq F] (a : Reading P)
    (claims : List C) (observe : Moment → Result P → C → Except E F) (liftStage : Issue → E)
    {raw : List (Stage P)} {out : Result P}
    (plan : noticeStages a.history.book a.history.notices a.knownThrough = .ok raw)
    (clear : Uncontested (byDecision raw))
    (ran : evaluate a.history.book a.history.notices a.knownThrough = .ok out) :
    check a claims observe liftStage = true ↔ ∀ c ∈ claims, ∃ v, observe a.cut out c = .ok v := by
  obtain ⟨xs,hxs,_,_,posted⟩ := evaluate_replays _ _ _ _ ran
  cases Except.ok.inj (hxs.symm.trans plan)
  have read : views a observe (byDecision raw) liftStage = .ok (observe a.cut out) := by
    simp [views,posted.read (observe a.cut),Except.mapError]
  have sched : schedule a = .ok (byDecision raw) := by simp [schedule,plan,Except.map]
  rw [checked_orders a claims observe liftStage sched read]
  unfold checkOrder
  constructor
  · intro h c mem
    have same := h _ (original_order (byDecision raw))
    rw [read] at same
    obtain ⟨v,hv,_⟩ := (equalValues_iff _ _).mp (List.all_eq_true.mp same c mem)
    exact ⟨v,hv⟩
  · intro h order allowed
    cases uncontested_order allowed clear
    rw [read]
    apply List.all_eq_true.mpr
    intro c mem
    obtain ⟨v,hv⟩ := h c mem
    exact (equalValues_iff _ _).mpr ⟨v,hv,hv⟩

/-- При установленной очередности одна успешная публичная проводка даёт исход
сразу для всех успешно прочитанных показателей, независимо от их количества. -/
theorem joint_of_uncontested [DecidableEq P] (admit : Reading P → Prop) (claims : List C)
    (observe : Moment → Result P → C → Except E F) (liftStage : Issue → E)
    (inputs : ∀ a, admit a → ∃ raw out,
      noticeStages a.history.book a.history.notices a.knownThrough = .ok raw ∧
      Uncontested (byDecision raw) ∧ evaluate a.history.book a.history.notices a.knownThrough = .ok out ∧
      ∀ c ∈ claims, ∃ v, observe a.cut out c = .ok v) :
    JointlyRealizable (model admit claims observe liftStage) := by
  intro a valid
  obtain ⟨raw,out,plan,clear,ran,values⟩ := inputs a valid
  obtain ⟨xs,hxs,_,_,posted⟩ := evaluate_replays _ _ _ _ ran
  cases Except.ok.inj (hxs.symm.trans plan)
  have sched : schedule a = .ok (byDecision raw) := by simp [schedule,plan,Except.map]
  have read : views a observe (byDecision raw) liftStage = .ok (observe a.cut out) := by
    simp [views,posted.read (observe a.cut),Except.mapError]
  refine ⟨observe a.cut out,⟨byDecision raw,sched,read⟩,?_⟩
  intro order c f ⟨mem,other,found,allowed,law⟩
  cases Except.ok.inj (found.symm.trans sched)
  cases uncontested_order allowed clear
  obtain ⟨v,hv⟩ := values c mem
  exact ⟨v,by simpa [read,Except.bind,hv] using law.symm,hv⟩

theorem joint_iff_all_checks [DecidableEq P] [DecidableEq F] (admit : Reading P → Prop) (c₀ : C)
    (cs : List C) (observe : Moment → Result P → C → Except E F) (liftStage : Issue → E) :
    JointlyRealizable (model admit (c₀ :: cs) observe liftStage) ↔
      ∀ a, admit a → check a (c₀ :: cs) observe liftStage = true := by
  constructor
  · intro joint a legal
    exact (check_iff_witness a c₀ cs observe admit liftStage).mpr (joint a legal)
  · intro checks a legal
    exact (check_iff_witness a c₀ cs observe admit liftStage).mp (checks a legal)

theorem joint_restrict [DecidableEq P] (admit : Reading P → Prop) (small large : List C)
    (observe : Moment → Result P → C → Except E F) (included : ∀ c ∈ small, c ∈ large)
    (liftStage : Issue → E) (joint : JointlyRealizable (model admit large observe liftStage)) : JointlyRealizable (model admit small observe liftStage) := by
  intro a legal
  obtain ⟨o,possible,all⟩ := joint a legal
  refine ⟨o,possible,?_⟩
  intro order c f law
  exact all order c f ⟨included c law.1,law.2⟩

/-- Две группы наблюдений одной книги можно проверять отдельно: допустимый
исход однозначно задан каноническим порядком проводки на данном срезе. -/
theorem joint_append_iff [DecidableEq P] (admit : Reading P → Prop) (left right : List C)
    (observe : Moment → Result P → C → Except E F) (liftStage : Issue → E) :
    JointlyRealizable (model admit (left ++ right) observe liftStage) ↔
      JointlyRealizable (model admit left observe liftStage) ∧
      JointlyRealizable (model admit right observe liftStage) := by
  constructor
  · intro h
    exact ⟨joint_restrict admit left _ observe (fun _ hc => List.mem_append_of_mem_left _ hc) liftStage h,
      joint_restrict admit right _ observe (fun _ hc => List.mem_append_of_mem_right _ hc) liftStage h⟩
  · intro ⟨hl,hr⟩ a valid
    obtain ⟨ol,⟨xs,hxs,hol⟩,sl⟩ := hl a valid
    obtain ⟨orr,⟨ys,hys,hor⟩,sr⟩ := hr a valid
    have eqs := Except.ok.inj (hxs.symm.trans hys)
    subst ys
    have eqo := Except.ok.inj (hol.symm.trans hor)
    subst orr
    refine ⟨ol,⟨xs,hxs,hol⟩,?_⟩
    intro order c f law
    have split (l : List C) : c ∈ l ++ right ↔ c ∈ l ∨ c ∈ right := by
      induction l with
      | nil => simp
      | cons x xs ih => simp [List.cons_append,List.mem_cons,ih,or_assoc]
    cases (split left).mp law.1 with
    | inl h => exact sl order c f ⟨h,law.2⟩
    | inr h => exact sr order c f ⟨h,law.2⟩

end Observed

def model [DecidableEq P] (admit : Reading P → Prop) (claims : List C)
    (observe : Moment → Result P → C → Except Issue F) :
    Model (File P) Unit (List (Stage P)) C (Except Issue F) (C → Except Issue F) :=
  Observed.model admit claims observe id

def check [DecidableEq P] [DecidableEq F] (a : Reading P) (claims : List C)
    (observe : Moment → Result P → C → Except Issue F) : Bool :=
  Observed.check a claims observe id

theorem check_iff_witness [DecidableEq P] [DecidableEq F] (a : Reading P) (c₀ : C) (cs : List C)
    (observe : Moment → Result P → C → Except Issue F) (admit : Reading P → Prop) :
    let m := model admit (c₀ :: cs) observe
    check a (c₀ :: cs) observe = true ↔
      ∃ o, m.possible a o ∧ ∀ order c f, m.derives a order c f → m.satisfies o c f :=
  Observed.check_iff_witness a c₀ cs observe admit id

theorem joint_iff_all_checks [DecidableEq P] [DecidableEq F] (admit : Reading P → Prop) (c₀ : C)
    (cs : List C) (observe : Moment → Result P → C → Except Issue F) :
    JointlyRealizable (model admit (c₀ :: cs) observe) ↔
      ∀ a, admit a → check a (c₀ :: cs) observe = true :=
  Observed.joint_iff_all_checks admit c₀ cs observe id

theorem joint_restrict [DecidableEq P] (admit : Reading P → Prop) (small large : List C)
    (observe : Moment → Result P → C → Except Issue F) (included : ∀ c ∈ small, c ∈ large)
    (joint : JointlyRealizable (model admit large observe)) : JointlyRealizable (model admit small observe) :=
  Observed.joint_restrict admit small large observe included id joint

end Obligations.Audit.SetoffOrderRealizability
