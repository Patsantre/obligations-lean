import Audit.ChoiceOrderFields
import Audit.ParagraphConflict
import Audit.PublicActPortions
import Audit.PublicActSetoff

namespace Obligations.Audit.ChoiceLossDamages
open ChoiceLossBook ChoiceTiming Consistency

/-- Отчёт по утрате именно вещи А. При ином предмете или отсутствии выбора
расчёт по основанию утраты уже выбранной А не применяется. -/
inductive Report (Party Act : Type) where
  | outside (choice : Outcome)
  | assessed (status : Impossibility.Status) (inKind : Nat) (award : Damages.Award Party Act)

def read [DecidableEq P] (c : Case P) (prior : List (Event Bool)) (cut known : Surety.Moment)
    (reading : Reading) (againstDebtor : Bool) (file : Damages.File String P) (pay : String → Nat → A) :
    Except (Damages.Issue String) (Report P A) := do
  if cut.before c.loss.when || known.before cut then throw .chronology
  let choice ← ChoiceLossBook.read c prior known reading
  match choice with
  | .affected _ _ =>
    let r ← c.loss.apply (c.book false) cut known
    return .assessed r.status (← r.inKind) (← r.lossAward againstDebtor file pay)
  | x => return .outside x

def refFor (loss : Impossibility.Loss P) (againstDebtor : Bool) : Damages.Ref String P :=
  let k := loss.target
  let sides := if againstDebtor then (k.debtor,k.creditor) else (k.creditor,k.debtor)
  ⟨k.contract,k.duty,loss.id,sides.1,sides.2,loss.when⟩

private theorem loss_award_eq [DecidableEq P] (r : Impossibility.Result P) (side : Bool)
    (file : Damages.File String P) (pay : String → Nat → A) :
    let ref := refFor r.loss side
    let answers := if side then r.debtorAnswers else r.creditorAnswers
    r.lossAward side file pay = (do
      if file.ref != ref then throw Damages.Issue.scope
      file.award (some ⟨ref,if answers then .liable else .excused⟩) r.cut r.asOf pay) := by
  cases side <;> rfl

private theorem scoped_award [DecidableEq P] (r : Impossibility.Result P) (side : Bool)
    (file : Damages.File String P) (pay : String → Nat → A) (same : file.ref = refFor r.loss side) :
    r.lossAward side file pay = file.award (some ⟨file.ref,
      if (if side then r.debtorAnswers else r.creditorAnswers) then .liable else .excused⟩) r.cut r.asOf pay := by
  rw [loss_award_eq,← same]
  cases side <;> simp

/-- Выбор устанавливается на момент утраты. Размер и непогашенное требование
об убытках оцениваются на единую последующую дату обеих денежных моделей. -/
theorem joint_award [DecidableEq P] (c : Case P) (events : List (Event Bool)) (cut known : Surety.Moment)
    (reading : Reading) (againstDebtor : Bool) (h : FullDamagesConsistency.History String P)
    (pay : String → Nat → A) (e : Election (agreement c.holder))
    (selected : selection c events = some e) (lost : e.selected = false)
    (formed : c.formed ≤ c.loss.when.day)
    (occurred : c.loss.occurred.atTime known = some true)
    (atLoss : c.loss.apply (c.book false) c.loss.when known = .ok initial)
    (initialKind : initial.inKind = .ok n)
    (atCut : c.loss.apply (c.book false) cut known = .ok r) (kind : r.inKind = .ok remaining)
    (same : h.file.ref = refFor c.loss againstDebtor)
    (liable : (if againstDebtor then r.debtorAnswers else r.creditorAnswers) = true)
    (valid : (FullDamagesConsistency.model String P A).admissible ⟨h,cut,known,()⟩) :
    let a : Assessment (ChoiceConsistency.Declaration Bool) Unit :=
      ⟨⟨agreement c.holder,e.priorStage,e.initiative,e.selected⟩,c.loss.when,known,()⟩
    Composition.Witness (ChoiceConsistency.alternative Bool) a (some false) ∧
      ∃ loss balance award, Composition.Witness (FullDamagesConsistency.model String P A)
        ⟨h,cut,known,()⟩ (loss,balance) ∧
        read c events cut known reading againstDebtor h.file pay = .ok (.assessed r.status remaining award) ∧
        award.damages = balance ∧
        award.damagesDuty = Money.paymentDuty h.file.ref.debtor h.file.ref.creditor (pay h.file.market.currency) balance := by
  have clock := c.loss.known_at_cut _ _ _ atLoss
  have seen := c.loss.known_at_cut _ _ _ atCut
  have order : cut.before c.loss.when = false := by
    cases early : cut.before c.loss.when with
    | false => rfl
    | true =>
      rw [c.loss.before_event _ _ _ seen early] at atCut
      cases atCut
      cases againstDebtor <;> contradiction
  obtain ⟨choice,effect⟩ := fixed_result c events known clock formed occurred e selected reading
  simp [lost,atLoss,initialKind,Except.bind,Except.map] at effect
  have source : Paragraphs.Specializes (FullDamagesConsistency.model String P A)
      (Paragraphs.entry ⟨.liability,0⟩).statement := by
    repeat first | exact .direct | apply Paragraphs.Specializes.typeArg | apply Paragraphs.Specializes.arg
  obtain ⟨⟨loss,balance⟩,w⟩ := source.realizable (Paragraphs.entry ⟨.liability,0⟩).proved _ valid
  obtain ⟨award,paid,money,_⟩ := w.2 () pay (.award _) rfl
  change h.file.award (some ⟨h.file.ref,.liable⟩) cut known pay = .ok award at paid
  obtain ⟨event,dates⟩ := c.loss.apply_context (c.book false) cut known r atCut
  have result := scoped_award r againstDebtor h.file pay (event.symm ▸ same)
  rw [liable,if_pos rfl] at result
  rw [dates.1,dates.2,paid] at result
  refine ⟨lost ▸ choice,loss,balance,award,w,?_,money,?_⟩
  · simp [read,order,seen,effect,atCut,kind,result,bind,Except.bind,pure,Except.pure]
  · change award.damages = balance at money
    rw [← money]
    exact FullDamagesConsistency.damages_duty_for_balance _ _ _ _ valid _ paid

/-- Последствия только для требования, основанного на утрате уже выбранной А. -/
inductive Position where
  | outside (choice : Outcome)
  | assessed (status : Impossibility.Status) (inKind damages : Nat)
  | issue (reason : Damages.Issue String)
  deriving DecidableEq

def atDate [DecidableEq P] (h : ChoiceOrderFields.Hearing P) (order : h.Order) (cut : Surety.Moment)
    (againstDebtor : Bool) (file : Damages.File String P) : Position :=
  match read h.caseFile (h.prior ++ ChoiceLossOrder.earlierEvents h.left h.right order) cut h.seen
      h.reading againstDebtor file (fun _ n => n) with
  | .error err => .issue err
  | .ok (.outside x) => .outside x
  | .ok (.assessed status qty award) => .assessed status qty award.damages

def datedReports [DecidableEq P] (h : ChoiceOrderFields.Hearing P) (a b : h.Constraints)
    (cuts : List Surety.Moment) (againstDebtor : Bool) (file : Damages.File String P) :=
  (ChoiceLossOrder.orders (a ++ b)).map fun order =>
    (order,h.selected order,h.loss order,cuts.map fun cut => (cut,atDate h order cut againstDebtor file))

theorem dated_exact [DecidableEq P] (h : ChoiceOrderFields.Hearing P) (a b : h.Constraints)
    (cuts : List Surety.Moment) (againstDebtor : Bool) (file : Damages.File String P)
    (o : ParagraphFields.Outcome ChoiceOrderFields.Field h.Fields) (positions) :
    (o .order,o .selected,o .loss,positions) ∈ datedReports h a b cuts againstDebtor file ↔
      (∃ row ∈ h.merged a b, ParagraphFields.extendsReport o row) ∧
        positions = cuts.map (fun cut => (cut,atDate h (o .order) cut againstDebtor file)) := by
  rw [h.merged_exact]
  constructor
  · intro mem
    obtain ⟨order,found,eq⟩ := List.mem_map.mp mem
    obtain ⟨same,eq⟩ := Prod.mk.inj eq
    subst order
    obtain ⟨sel,eq⟩ := Prod.mk.inj eq
    obtain ⟨loss,dates⟩ := Prod.mk.inj eq
    obtain ⟨seq,edges⟩ := (ChoiceLossOrder.orders_exact ..).mp found
    exact ⟨⟨⟨seq,fun e he => edges e (List.mem_append_of_mem_left _ he)⟩,
      ⟨seq,fun e he => edges e (List.mem_append_of_mem_right _ he)⟩,sel.symm,loss.symm⟩,dates.symm⟩
  · rintro ⟨⟨ha,hb,sel,loss⟩,rfl⟩
    refine List.mem_map.mpr ⟨o .order,(ChoiceLossOrder.orders_exact ..).mpr ⟨ha.1,?_⟩,?_⟩
    · intro e he
      exact ((ChoiceLossBook.mem_append e a b).mp he).elim (ha.2 e) (hb.2 e)
    · simp [sel,loss]

/-- Наблюдения относятся к одному порядку событий даже при нескольких
датах выплаты. Ошибка расчёта хранится в отчёте своей датой. -/
def matchingOrders [DecidableEq P] (h : ChoiceOrderFields.Hearing P) (a b : h.Constraints)
    (observations : List (Surety.Moment × Position)) (againstDebtor : Bool) (file : Damages.File String P) :=
  (ChoiceLossOrder.orders (a ++ b)).filter fun order => observations.all fun item =>
    atDate h order item.1 againstDebtor file == item.2

theorem matching_exact [DecidableEq P] (h : ChoiceOrderFields.Hearing P) (a b : h.Constraints)
    (obs : List (Surety.Moment × Position)) (againstDebtor : Bool) (file : Damages.File String P) (order) :
    order ∈ matchingOrders h a b obs againstDebtor file ↔ ChoiceLossOrder.Admissible (a ++ b) order ∧
      ∀ item ∈ obs, atDate h order item.1 againstDebtor file = item.2 := by
  simp [matchingOrders,List.mem_filter,ChoiceLossOrder.orders_exact,List.all_eq_true]

theorem dated_award_witness [DecidableEq P] (h : ChoiceOrderFields.Hearing P) (a b : h.Constraints)
    (o : ParagraphFields.Outcome ChoiceOrderFields.Field h.Fields)
    (member : ∃ row ∈ h.merged a b, ParagraphFields.extendsReport o row)
    (lost : o .selected = some false) (cut : Surety.Moment) (againstDebtor : Bool)
    (facts : FullDamagesConsistency.History String P)
    (formed : h.caseFile.formed ≤ h.caseFile.loss.when.day)
    (occurred : h.caseFile.loss.occurred.atTime h.seen = some true)
    (atLoss : h.caseFile.loss.apply (h.caseFile.book false) h.caseFile.loss.when h.seen = .ok initial)
    (initialKind : initial.inKind = .ok n)
    (atCut : h.caseFile.loss.apply (h.caseFile.book false) cut h.seen = .ok r) (kind : r.inKind = .ok remaining)
    (same : facts.file.ref = refFor h.caseFile.loss againstDebtor)
    (liable : (if againstDebtor then r.debtorAnswers else r.creditorAnswers) = true)
    (valid : (FullDamagesConsistency.model String P Nat).admissible ⟨facts,cut,h.seen,()⟩) :
    ∃ loss balance, Composition.Witness (FullDamagesConsistency.model String P Nat)
      ⟨facts,cut,h.seen,()⟩ (loss,balance) ∧
      atDate h (o .order) cut againstDebtor facts.file = .assessed r.status remaining balance := by
  obtain ⟨_,_,sel,_⟩ := (h.merged_exact a b o).mp member
  rw [sel] at lost
  unfold ChoiceOrderFields.Hearing.selected at lost
  cases eq : selection h.caseFile (h.prior ++ ChoiceLossOrder.earlierEvents h.left h.right (o .order)) with
  | none => simp [eq] at lost
  | some e =>
    simp [eq] at lost
    obtain ⟨_,loss,balance,award,w,paid,money,_⟩ := joint_award h.caseFile _ cut h.seen h.reading againstDebtor
      facts (fun _ n => n) e eq (Option.some.inj lost) formed occurred atLoss initialKind atCut kind same liable valid
    exact ⟨loss,balance,w,by simp [atDate,paid,money]⟩

private def allowed (links : ChoiceLossOrder.Links m n) (order : List (ChoiceLossOrder.Mark m n)) :=
  links.all (fun e => ChoiceLossOrder.before e.1 e.2 order)

/-- Ведомость выбора сообщает свой порядок событий и наблюдения о предмете.
Ведомость утраты сообщает свой порядок, денежная ведомость — датированные
наблюдения. Остальные части реестра остаются непроверенными. -/
def chronologyCheck [DecidableEq P] (h : ChoiceOrderFields.Hearing P) (a b : h.Constraints)
    (subjects : List (Option Bool)) (observations : List (Surety.Moment × Position))
    (againstDebtor : Bool) (file : Damages.File String P) (order : h.Order) :
    Paragraphs.Paragraph → Option Bool
  | ⟨.notion,⟨3,_⟩⟩ => some (allowed a order &&
      subjects.all (fun subject => h.selected order == subject))
  | ⟨.termination,⟨9,_⟩⟩ => some (allowed b order)
  | ⟨.liability,⟨0,_⟩⟩ => some (observations.all (fun item =>
      atDate h order item.1 againstDebtor file == item.2))
  | _ => none

theorem chronology_remaining [DecidableEq P] (h : ChoiceOrderFields.Hearing P) (a b : h.Constraints)
    (subjects : List (Option Bool)) (obs : List (Surety.Moment × Position))
    (side : Bool) (file : Damages.File String P) (order : h.Order) :
    order ∈ ParagraphReview.remaining (ChoiceLossOrder.orders [])
      (chronologyCheck h a b subjects obs side file) ↔
      order ∈ matchingOrders h a b obs side file ∧ ∀ s ∈ subjects, h.selected order = s := by
  rw [ParagraphReview.remaining_exact,matching_exact]
  constructor
  · rintro ⟨member,ok⟩
    have seq := ((ChoiceLossOrder.orders_exact ..).mp member).1
    have choice := ok (⟨.notion,3⟩ : Paragraphs.Paragraph)
    have loss := ok (⟨.termination,9⟩ : Paragraphs.Paragraph)
    have positions := ok (⟨.liability,0⟩ : Paragraphs.Paragraph)
    simp [chronologyCheck,allowed,List.all_eq_true,ChoiceLossOrder.before_exact] at choice loss positions
    exact ⟨⟨⟨seq,fun e he => ((ChoiceLossBook.mem_append e a b).mp he).elim (choice.1 e) (loss e)⟩,positions⟩,choice.2⟩
  · rintro ⟨⟨⟨seq,edges⟩,observed⟩,chosen⟩
    refine ⟨(ChoiceLossOrder.orders_exact ..).mpr ⟨seq,by simp⟩,fun p => ?_⟩
    have left (e) (mem : e ∈ a) := edges e (List.mem_append_of_mem_left _ mem)
    have right (e) (mem : e ∈ b) := edges e (List.mem_append_of_mem_right _ mem)
    unfold chronologyCheck
    split <;> simp [allowed,List.all_eq_true,ChoiceLossOrder.before_exact,left,right] <;> first | assumption | exact ⟨left,chosen⟩

theorem chronology_core_none [DecidableEq P] (h : ChoiceOrderFields.Hearing P) (a b : h.Constraints)
    (subjects : List (Option Bool)) (obs : List (Surety.Moment × Position))
    (side : Bool) (file : Damages.File String P) :
    ParagraphConflict.core (ChoiceLossOrder.orders []) (chronologyCheck h a b subjects obs side file) = none ↔
      ∃ order ∈ matchingOrders h a b obs side file, ∀ s ∈ subjects, h.selected order = s := by
  rw [ParagraphConflict.core_none]
  exact exists_congr (fun _ => chronology_remaining ..)

private theorem affected_selection [DecidableEq P] (c : Case P) (events : List (Event Bool))
    (seen : Surety.Moment) (reading : Reading)
    (reported : ChoiceLossBook.read c events seen reading = .ok (.affected status qty)) :
    ∃ e, selection c events = some e ∧ e.selected = false := by
  unfold ChoiceLossBook.read at reported
  simp only [bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at reported
  repeat' first | split at reported | contradiction
  all_goals try simp at reported
  all_goals simp_all

private theorem assessed_source [DecidableEq P] (h : ChoiceOrderFields.Hearing P) (order : h.Order)
    (cut : Surety.Moment) (side : Bool) (file : Damages.File String P)
    (observed : atDate h order cut side file = .assessed status qty balance) :
    let events := h.prior ++ ChoiceLossOrder.earlierEvents h.left h.right order
    (∃ e, selection h.caseFile events = some e ∧ e.selected = false) ∧
    ∃ r award, h.caseFile.loss.apply (h.caseFile.book false) cut h.seen = .ok r ∧
      r.status = status ∧ r.inKind = .ok qty ∧
      r.lossAward side file (fun _ n => n) = .ok award ∧ award.damages = balance := by
  unfold atDate read at observed
  simp only [bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at observed
  repeat' first | split at observed | contradiction
  rename_i src
  repeat' first | split at src | contradiction
  all_goals try simp at src
  all_goals
    cases src
    obtain ⟨rfl,rfl⟩ := ‹_ ∧ _›
    injection observed with st units amount
    subst status
    subst qty
    exact ⟨affected_selection _ _ _ _ (by assumption),_,_,by assumption,by assumption,by assumption,by assumption,amount⟩

/-- Сумма по утрате учитывает решение об ответственности. Полный расчёт
убытков по тем же фактам даёт сумму при условии ответственности. -/
theorem observed_balance [DecidableEq P] (h : ChoiceOrderFields.Hearing P) (a b : h.Constraints)
    (subjects : List (Option Bool)) (obs : List (Surety.Moment × Position)) (side : Bool)
    (facts : FullDamagesConsistency.History String P) (order : h.Order)
    (live : order ∈ ParagraphReview.remaining (ChoiceLossOrder.orders [])
      (chronologyCheck h a b subjects obs side facts.file))
    (recorded : (cut,Position.assessed status qty balance) ∈ obs)
    (valid : (FullDamagesConsistency.model String P Nat).admissible ⟨facts,cut,h.seen,()⟩) :
    (∃ e, selection h.caseFile (h.prior ++ ChoiceLossOrder.earlierEvents h.left h.right order) = some e ∧ e.selected = false ∧
      Composition.Witness (ChoiceConsistency.alternative Bool)
        ⟨⟨agreement h.caseFile.holder,e.priorStage,e.initiative,e.selected⟩,h.caseFile.loss.when,h.seen,()⟩
        (some false)) ∧
    ∃ r loss total, h.caseFile.loss.apply (h.caseFile.book false) cut h.seen = .ok r ∧
      r.status = status ∧ r.inKind = .ok qty ∧
      Composition.Witness (FullDamagesConsistency.model String P Nat) ⟨facts,cut,h.seen,()⟩ (loss,total) ∧
      let answers := if side then r.debtorAnswers else r.creditorAnswers
      balance = (if answers then total else 0) ∧
      (balance = 0 ↔ answers = false ∨ loss.net ≤ Damages.sumCredits facts.entries .paidDamages) := by
  have matching := ((chronology_remaining ..).mp live).1
  have observation := ((matching_exact ..).mp matching).2 _ recorded
  obtain ⟨⟨e,selected,subject⟩,r,award,applied,st,units,paid,amount⟩ := assessed_source _ _ _ _ _ observation
  obtain ⟨event,dates⟩ := h.caseFile.loss.apply_context _ _ _ _ applied
  have ref : facts.file.ref = refFor r.loss side := by
    apply Classical.byContradiction
    intro mismatch
    rw [loss_award_eq] at paid
    simp [mismatch,bind,Except.bind,throw,MonadExceptOf.throw] at paid
  have clock : h.seen.before cut = false := h.caseFile.loss.known_at_cut _ _ _ applied
  have occurred := valid.2.2.2.2.2.2.2.2.1
  change cut.before facts.file.ref.occurred = false at occurred
  have atEvent : h.seen.before h.caseFile.loss.when = false := by
    have sameTime := congrArg Damages.Ref.occurred ref
    rw [event] at sameTime
    change facts.file.ref.occurred = h.caseFile.loss.when at sameTime
    rw [sameTime] at occurred
    simp [Surety.Moment.before] at clock occurred ⊢
    omega
  refine ⟨⟨e,selected,subject,subject ▸ selection_witness _ _ _ atEvent e selected⟩,?_⟩
  obtain ⟨⟨loss,total⟩,w⟩ := FullDamagesConsistency.damages_realizable _ valid
  refine ⟨r,loss,total,applied,st,units,w,?_⟩
  have net := FullDamagesConsistency.witness_balance _ (fun _ n => n) w
  change total = loss.net - Damages.sumCredits facts.entries .paidDamages at net
  cases decision : (if side then r.debtorAnswers else r.creditorAnswers) with
  | false =>
    have excused : r.lossAward side facts.file (fun _ n => n) =
        facts.file.award (some ⟨facts.file.ref,.excused⟩) r.cut r.asOf (fun _ n => n) := by
      simpa [decision] using scoped_award r side facts.file (fun _ n => n) ref
    rw [excused,dates.1,dates.2] at paid
    have complete := (FullDamagesConsistency.file_evidence _ valid).1
    change facts.file.completeThrough.before cut = false at complete
    simp [Damages.File.award,Damages.File.actionable,clock,complete,occurred,Damages.Breach.liability,
      Damages.LiabilityFinding.liable,pure,Except.pure,bind,Except.bind] at paid
    subst award
    simpa using amount.symm
  | true =>
    rw [scoped_award r side facts.file _ ref,decision,if_pos rfl,dates.1,dates.2] at paid
    change facts.file.award (some ⟨facts.file.ref,.liable⟩) cut h.seen (fun _ n => n) = .ok award at paid
    obtain ⟨other,read,eq,_⟩ := w.2 () (fun _ n => n) (.award _) rfl
    change facts.file.award (some ⟨facts.file.ref,.liable⟩) cut h.seen _ = .ok other at read
    rw [paid] at read
    cases read
    change award.damages = total at eq
    change balance = total ∧ (balance = 0 ↔ true = false ∨ loss.net ≤ Damages.sumCredits facts.entries .paidDamages)
    simp only [Bool.true_eq_false,false_or]
    omega

/-- Положительная сумма в принятом наблюдении о гибели уже выбранной А
восстанавливает выбор и свидетельство денежного требования по тому же делу. -/
theorem observed_positive_witness [DecidableEq P] (h : ChoiceOrderFields.Hearing P) (a b : h.Constraints)
    (subjects : List (Option Bool)) (obs : List (Surety.Moment × Position)) (side : Bool)
    (facts : FullDamagesConsistency.History String P) (order : h.Order)
    (live : order ∈ ParagraphReview.remaining (ChoiceLossOrder.orders [])
      (chronologyCheck h a b subjects obs side facts.file))
    (recorded : (cut,Position.assessed status qty balance) ∈ obs) (positive : 0 < balance)
    (valid : (FullDamagesConsistency.model String P Nat).admissible ⟨facts,cut,h.seen,()⟩) :
    (∃ e, selection h.caseFile (h.prior ++ ChoiceLossOrder.earlierEvents h.left h.right order) = some e ∧ e.selected = false ∧
      Composition.Witness (ChoiceConsistency.alternative Bool)
        ⟨⟨agreement h.caseFile.holder,e.priorStage,e.initiative,e.selected⟩,h.caseFile.loss.when,h.seen,()⟩
        (some false)) ∧
    ∃ loss, Composition.Witness (FullDamagesConsistency.model String P Nat) ⟨facts,cut,h.seen,()⟩ (loss,balance) := by
  obtain ⟨choice,r,loss,total,_,_,_,w,amount,_⟩ :=
    observed_balance h a b subjects obs side facts order live recorded valid
  refine ⟨choice,loss,?_⟩
  cases decision : (if side then r.debtorAnswers else r.creditorAnswers) <;> rw [decision] at amount
  · simp at amount
    omega
  · have equal : balance = total := by simpa using amount
    exact equal ▸ w

/-- Законное исполнение через третье лицо остаётся возможным. На том же
срезе наблюдение согласуется с фактической и правовой оценками препятствия
и с расчётом убытков при условии ответственности. -/
theorem observed_alternative [DecidableEq P] (h : ChoiceOrderFields.Hearing P) (a b : h.Constraints)
    (subjects : List (Option Bool)) (obs : List (Surety.Moment × Position)) (side : Bool)
    (facts : FullDamagesConsistency.History String P) (order : h.Order) (ban : PublicAct.Ban P)
    (live : order ∈ ParagraphReview.remaining (ChoiceLossOrder.orders [])
      (chronologyCheck h a b subjects obs side facts.file))
    (recorded : (cut,Position.assessed status qty balance) ∈ obs)
    (valid : (FullDamagesConsistency.model String P Nat).admissible ⟨facts,cut,h.seen,()⟩)
    (route : (AlternativePerformanceConsistency.model P).admissible
      ⟨⟨h.caseFile.book false,h.caseFile.loss,ban⟩,cut,h.seen,()⟩) :
    status = .stillPossible ∧ balance = 0 ∧
    (∃ e, selection h.caseFile (h.prior ++ ChoiceLossOrder.earlierEvents h.left h.right order) = some e ∧
      e.selected = false ∧ Composition.Witness (ChoiceConsistency.alternative Bool)
        ⟨⟨agreement h.caseFile.holder,e.priorStage,e.initiative,e.selected⟩,h.caseFile.loss.when,h.seen,()⟩
        (some false)) ∧
    ∃ r legal loss total, Composition.Witness (AlternativePerformanceConsistency.model P)
        ⟨⟨h.caseFile.book false,h.caseFile.loss,ban⟩,cut,h.seen,()⟩ (r,legal) ∧
      legal.status = .unaffected ∧ r.inKind = .ok qty ∧
      Composition.Witness (FullDamagesConsistency.model String P Nat) ⟨facts,cut,h.seen,()⟩ (loss,total) := by
  obtain ⟨choice,r,loss,total,applied,st,units,money,amount,_⟩ :=
    observed_balance h a b subjects obs side facts order live recorded valid
  have source : Paragraphs.Specializes (AlternativePerformanceConsistency.model P)
      (Paragraphs.entry ⟨.termination,10⟩).statement := by
    repeat first | exact .direct | apply Paragraphs.Specializes.typeArg | apply Paragraphs.Specializes.arg
  obtain ⟨⟨result,legal⟩,w⟩ := source.realizable (Paragraphs.entry ⟨.termination,10⟩).proved _ route
  have factual := w.2 () () (.factual _) rfl
  change h.caseFile.loss.apply (h.caseFile.book false) cut h.seen = .ok result at factual
  rw [applied] at factual
  cases factual
  have shape : r = _ := w.1.1
  have law : legal = _ := w.1.2
  refine ⟨st.symm.trans (congrArg Impossibility.Result.status shape),?_,choice,r,legal,loss,total,w,?_,units,money⟩
  · rw [shape] at amount
    cases side <;> simpa using amount
  · rw [law]

/-- Последствие акта для предмета, выбранного к моменту утраты. -/
inductive ActPosition where
  | choiceOpen | otherTarget | assessed (status : PublicAct.Status) | issue (reason : Damages.Issue String)
  deriving DecidableEq

def actAt [DecidableEq P] (h : ChoiceOrderFields.Hearing P) (order : h.Order)
    (ban : PublicAct.Ban P) (cut : Surety.Moment) : ActPosition :=
  if cut.before h.caseFile.loss.when || h.seen.before cut then .issue .chronology else
  match h.selected order with
  | none => .choiceOpen
  | some subject =>
    let key := if subject then otherKey h.caseFile else h.caseFile.loss.target
    if key != ban.target then .otherTarget else
    match ban.assess (h.caseFile.book subject) cut h.seen with
    | .error e => .issue e
    | .ok result => .assessed result.status

/-- На одну дату считываются оба остатка по всему выбранному обязательству.
Открытый выбор, чужой предмет и ошибки не порождают числового остатка. -/
inductive BookPosition where
  | choiceOpen | otherTarget | assessed (status : Option PublicAct.Status) (legal performance : Nat)
  | issue (reason : Damages.Issue String)
  deriving DecidableEq

private def balances [DecidableEq P] (ban : PublicAct.Ban P) (r : PublicAct.Result P) :
    Except (Damages.Issue String) BookPosition := do
  let legal ← r.legal.remaining ban.target r.cut r.asOf
  let performance ← r.performance.remaining ban.target r.cut r.asOf
  return .assessed (r.assessments.lookup ban.id) legal performance

def booksAt [DecidableEq P] (h : ChoiceOrderFields.Hearing P) (order : h.Order)
    (ban : PublicAct.Ban P) (cut : Surety.Moment) (also : List (PublicAct.Ban P) := []) : BookPosition :=
  if cut.before h.caseFile.loss.when || h.seen.before cut then .issue .chronology else
  match h.selected order with
  | none => .choiceOpen
  | some subject =>
    let key := if subject then otherKey h.caseFile else h.caseFile.loss.target
    if key != ban.target then .otherTarget else
    match (PublicAct.project (h.caseFile.book subject) (ban :: also) cut h.seen).bind (balances ban) with
    | .error e => .issue e
    | .ok result => result

theorem books_status_among [DecidableEq P] (h : ChoiceOrderFields.Hearing P) (order : h.Order)
    (ban : PublicAct.Ban P) (cut : Surety.Moment) (also : List (PublicAct.Ban P)) (issued : cut.before ban.issued = false)
    (read : booksAt h order ban cut also = .assessed (some status) legal performance) :
    actAt h order ban cut = .assessed status := by
  cases clock : cut.before h.caseFile.loss.when || h.seen.before cut with
  | true => simp [booksAt,clock] at read
  | false =>
    cases selected : h.selected order with
    | none => simp [booksAt,clock,selected] at read
    | some subject =>
      let key := if subject then otherKey h.caseFile else h.caseFile.loss.target
      cases scope : key != ban.target with
      | true =>
        change ((if subject then otherKey h.caseFile else h.caseFile.loss.target) != ban.target) = true at scope
        simp only [booksAt,clock,selected,scope,if_pos rfl,Bool.false_eq_true,if_false] at read
        contradiction
      | false =>
        change ((if subject then otherKey h.caseFile else h.caseFile.loss.target) != ban.target) = false at scope
        simp only [booksAt,actAt,clock,selected,scope,Bool.false_eq_true,if_false] at read ⊢
        cases built : PublicAct.project (h.caseFile.book subject) (ban :: also) cut h.seen with
        | error err => simp [built,Except.bind] at read
        | ok r =>
          obtain ⟨effect,evaluated,lookup⟩ := PublicActRegister.projected_member _ _ _ _ built ban (.head _) issued
          cases l : r.legal.remaining ban.target r.cut r.asOf <;>
            cases p : r.performance.remaining ban.target r.cut r.asOf <;>
            simp [built,Except.bind,balances,bind,lookup,pure,Except.pure,l,p] at read
          simp [evaluated,read.1]

theorem books_status [DecidableEq P] (h : ChoiceOrderFields.Hearing P) (order : h.Order)
    (ban : PublicAct.Ban P) (cut : Surety.Moment) (issued : cut.before ban.issued = false)
    (read : booksAt h order ban cut = .assessed (some status) legal performance) :
    actAt h order ban cut = .assessed status :=
  books_status_among h order ban cut [] issued read

/-- Наблюдения на разных датах проверяются на одном порядке выбора. -/
def matchingBooks [DecidableEq P] (h : ChoiceOrderFields.Hearing P) (a b : h.Constraints)
    (obs : List (Surety.Moment × Position)) (side : Bool) (file : Damages.File String P)
    (ban : PublicAct.Ban P) (books : List (Surety.Moment × BookPosition)) (also : List (PublicAct.Ban P) := []) :=
  (matchingOrders h a b obs side file).filter fun order => books.all fun item =>
    booksAt h order ban item.1 also == item.2

theorem matching_books_exact [DecidableEq P] (h : ChoiceOrderFields.Hearing P) (a b : h.Constraints)
    (obs : List (Surety.Moment × Position)) (side : Bool) (file : Damages.File String P)
    (ban : PublicAct.Ban P) (books : List (Surety.Moment × BookPosition)) (order : h.Order) (also : List (PublicAct.Ban P) := []) :
    order ∈ matchingBooks h a b obs side file ban books also ↔ ChoiceLossOrder.Admissible (a ++ b) order ∧
      (∀ item ∈ obs, atDate h order item.1 side file = item.2) ∧
      ∀ item ∈ books, booksAt h order ban item.1 also = item.2 := by
  simp [matchingBooks,List.mem_filter,matching_exact,List.all_eq_true,and_assoc]

theorem act_alternative [DecidableEq P] (h : ChoiceOrderFields.Hearing P) (ban : PublicAct.Ban P)
    (order : h.Order) (cut : Surety.Moment) (selected : h.selected order = some false)
    (valid : (AlternativePerformanceConsistency.model P).admissible
      ⟨⟨h.caseFile.book false,h.caseFile.loss,ban⟩,cut,h.seen,()⟩) :
    ∃ r legal, Composition.Witness (AlternativePerformanceConsistency.model P)
        ⟨⟨h.caseFile.book false,h.caseFile.loss,ban⟩,cut,h.seen,()⟩ (r,legal) ∧
      actAt h order ban cut = .assessed legal.status ∧ legal.status = .unaffected := by
  obtain ⟨⟨r,legal⟩,w⟩ := AlternativePerformanceConsistency.alternative_realizable _ valid
  have evaluated := w.2 () () (.legal _) rfl
  change ban.assess (h.caseFile.book false) cut h.seen = .ok legal at evaluated
  have clock : h.seen.before cut = false := valid.1
  have started : cut.before h.caseFile.loss.when = false := valid.2.1
  have scope : ban.target = h.caseFile.loss.target := valid.2.2.2.1
  have result : legal = _ := w.1.2
  exact ⟨r,legal,w,by simp [actAt,clock,started,selected,scope,evaluated],congrArg PublicAct.Assessment.status result⟩

def withAct [DecidableEq P] (h : ChoiceOrderFields.Hearing P) (ban : PublicAct.Ban P)
    (acts : List (Surety.Moment × ActPosition)) (order : h.Order)
    (prior : Paragraphs.Paragraph → Option Bool) : Paragraphs.Paragraph → Option Bool
  | ⟨.termination,⟨10,_⟩⟩ => some (acts.all (fun item => actAt h order ban item.1 == item.2))
  | p => prior p

theorem withAct_remaining [DecidableEq P] (h : ChoiceOrderFields.Hearing P) (ban : PublicAct.Ban P)
    (acts : List (Surety.Moment × ActPosition)) (orders : List h.Order)
    (prior : h.Order → Paragraphs.Paragraph → Option Bool)
    (unreviewed : ∀ o, prior o ⟨.termination,10⟩ = none) (order : h.Order) :
    order ∈ ParagraphReview.remaining orders (fun o => withAct h ban acts o (prior o)) ↔
      order ∈ ParagraphReview.remaining orders prior ∧ ∀ item ∈ acts, actAt h order ban item.1 = item.2 := by
  rw [ParagraphReview.remaining_exact,ParagraphReview.remaining_exact]
  constructor
  · rintro ⟨mem,ok⟩
    refine ⟨⟨mem,fun p => ?_⟩,?_⟩
    · have hp := ok p
      unfold withAct at hp
      split at hp
      · change prior order ⟨.termination,10⟩ ≠ some false
        rw [unreviewed]
        decide
      · exact hp
    · have hp := ok (⟨.termination,10⟩ : Paragraphs.Paragraph)
      simpa [withAct,List.all_eq_true] using hp
  · rintro ⟨⟨mem,ok⟩,observed⟩
    refine ⟨mem,fun p => ?_⟩
    unfold withAct
    split
    · simpa [List.all_eq_true] using observed
    · exact ok _

theorem act_core_none [DecidableEq P] (h : ChoiceOrderFields.Hearing P) (a b : h.Constraints)
    (subjects : List (Option Bool)) (obs : List (Surety.Moment × Position)) (side : Bool)
    (file : Damages.File String P) (ban : PublicAct.Ban P) (acts : List (Surety.Moment × ActPosition)) :
    ParagraphConflict.core (ChoiceLossOrder.orders []) (fun o =>
      withAct h ban acts o (chronologyCheck h a b subjects obs side file o)) = none ↔
    ∃ order ∈ matchingOrders h a b obs side file,
      (∀ s ∈ subjects, h.selected order = s) ∧ ∀ item ∈ acts, actAt h order ban item.1 = item.2 := by
  rw [ParagraphConflict.core_none]
  apply exists_congr
  intro o
  rw [withAct_remaining h ban acts _ _ (fun _ => rfl),chronology_remaining]
  exact and_assoc

/-- Статусы из обеих книг проходят проверку четвёртого параграфа
на том же порядке и тех же датах, если акт уже издан. -/
theorem books_registry [DecidableEq P] (h : ChoiceOrderFields.Hearing P) (a b : h.Constraints)
    (obs : List (Surety.Moment × Position)) (side : Bool) (file : Damages.File String P)
    (ban : PublicAct.Ban P) (books : List (Surety.Moment × BookPosition)) (order : h.Order)
    {also : List (PublicAct.Ban P)} (member : order ∈ matchingBooks h a b obs side file ban books also)
    (statuses : List (Surety.Moment × PublicAct.Status))
    (backed : ∀ item ∈ statuses, item.1.before ban.issued = false ∧
      ∃ l p, (item.1,BookPosition.assessed (some item.2) l p) ∈ books) :
    order ∈ ParagraphReview.remaining (ChoiceLossOrder.orders []) (fun o =>
      withAct h ban (statuses.map (fun x => (x.1,.assessed x.2))) o
        (chronologyCheck h a b [] obs side file o)) := by
  obtain ⟨seq,dated,values⟩ := (matching_books_exact h a b obs side file ban books order also).mp member
  apply (withAct_remaining h ban _ _ _ (fun _ => rfl) order).mpr
  refine ⟨(chronology_remaining ..).mpr ⟨(matching_exact ..).mpr ⟨seq,dated⟩,by simp⟩,?_⟩
  intro item mem
  obtain ⟨entry,found,rfl⟩ := List.mem_map.mp mem
  obtain ⟨issued,l,p,record⟩ := backed entry found
  exact books_status_among h order ban entry.1 also issued (values _ record)

private def day (n : Nat) : Surety.Moment := ⟨n,0⟩

private def sellerRisk : Case String := {paintingCase with
  loss := {paintingCase.loss with debtorRisk := .assessed (.decided true (day 1))}}

private def expenses : Damages.File String String :=
  let ref := refFor sellerRisk.loss true
  {ref,market := ⟨"Москва","рубль",none,none,none,none,[]⟩,completeThrough := day 40,
   heads := [⟨"расходы",day 16,.decided true (day 16),.actual (.established 18000 (day 16))⟩],
   receipts := [⟨ref,"частичная выплата","рубль",day 18,day 18,.paidDamages,5000⟩]}

private def observe (c : Case String) (events : List (Event Bool)) (cut known : Nat)
    (file := expenses) := do
  match ← read c events (day cut) (day known) .fixedSubjectOnly true file (fun _ n => n) with
  | .outside x => return Sum.inl x
  | .assessed status qty award => return Sum.inr (status,qty,award.damages)

private def choose (subject : Bool) : List (Event Bool) :=
  [⟨.notice .debtor (.received 14),subject⟩]

example : observe sellerRisk (choose false) 17 30 = .ok (.inr (.riskRemains,0,18000)) ∧
    observe sellerRisk (choose false) 20 30 = .ok (.inr (.riskRemains,0,13000)) ∧
    observe paintingCase (choose false) 20 30 = .ok (.inr (.extinguished,0,0)) ∧
    observe sellerRisk (choose true) 20 30 = .ok (.inl (.otherSubject 1)) ∧
    observe sellerRisk [] 20 30 = .ok (.inl .openBeforeChoice) ∧
    observe sellerRisk (choose false) 14 30 = .error .chronology ∧
    observe sellerRisk (choose false) 20 19 = .error .chronology ∧
    observe sellerRisk (choose false) 20 30 {expenses with ref := {expenses.ref with duty := "Б"}} =
      .error .scope := by
  repeat' first | apply And.intro | rfl

private def notice (choice : Bool) : SameDay sellerRisk.loss.when.day :=
  ⟨⟨.notice .debtor (.received 15),choice⟩,rfl⟩
private def hearing : ChoiceOrderFields.Hearing String :=
  ⟨sellerRisk,[],[notice false],[notice true],day 30,.fixedSubjectOnly⟩
private def beforePayment : Surety.Moment × Position := (day 17,.assessed .riskRemains 0 18000)
private def afterPayment : Surety.Moment × Position := (day 20,.assessed .riskRemains 0 13000)
private def selectedB : Surety.Moment × Position := (day 20,.outside (.otherSubject 1))

#guard !(matchingOrders hearing [] [] [beforePayment,afterPayment] true expenses).isEmpty
#guard !(matchingOrders hearing [] [] [selectedB] true expenses).isEmpty
#guard (matchingOrders hearing [] [] [beforePayment,selectedB] true expenses).isEmpty
#guard (matchingOrders hearing [] [] [(day 20,.assessed .riskRemains 0 18000)] true expenses).isEmpty
#guard !(matchingOrders hearing [] [] [(day 14,.issue .chronology),afterPayment] true expenses).isEmpty
#guard !(matchingOrders hearing [] [] [(day 17,.outside .openBeforeChoice)] true expenses).isEmpty

private def review (subjects : List (Option Bool)) (obs : List (Surety.Moment × Position)) :=
  ParagraphConflict.core (ChoiceLossOrder.orders []) (chronologyCheck hearing [] [] subjects obs true expenses)

#guard (review [some false] [beforePayment,afterPayment]).isNone
example : review [some true] [beforePayment] = some [⟨.liability,0⟩,⟨.notion,3⟩] := rfl
example : review [] [beforePayment,selectedB] = some [⟨.liability,0⟩] := rfl

private def firstNotice : ChoiceLossOrder.Mark 1 1 := some (.inl 0)

example : ParagraphConflict.core (ChoiceLossOrder.orders [])
    (chronologyCheck hearing [(firstNotice,none)] [(none,firstNotice)] [] [] true expenses) =
    some [⟨.termination,9⟩,⟨.notion,3⟩] := rfl

private def assessmentFile : Damages.File String String :=
  let event := sellerRisk.loss.when
  let known := hearing.seen
  let yes := ClaimTransfer.Statutory.Evidence.decided true known
  {expenses with
    heads := [⟨"расходы",event,yes,.actual (.established 18000 known)⟩,
      ⟨"прибыль",event,yes,.profit yes ⟨0,0,0,0⟩⟩],
    infringerIncome := some ⟨event,yes,.established 0 known⟩}

private def assessedFacts (cut : Surety.Moment) : FullDamagesConsistency.History String String :=
  ⟨assessmentFile,"расходы","прибыль",18000,⟨0,0,0,0⟩,0,
    ((assessmentFile.entries cut hearing.seen).toOption.getD [])⟩

private def supportedAt (cut : Surety.Moment) (balance : Nat) :=
  ∃ loss, Composition.Witness (FullDamagesConsistency.model String String Nat)
    ⟨assessedFacts cut,cut,hearing.seen,()⟩ (loss,balance)

private def bothDates := [beforePayment,afterPayment]
private def surviving : hearing.Order := [firstNotice,none,(some (.inr 0) : ChoiceLossOrder.Mark 1 1)]

private theorem backed (cut : Surety.Moment) (balance : Nat)
    (member : (cut,Position.assessed .riskRemains 0 balance) ∈ bothDates) (positive : 0 < balance)
    (valid : (FullDamagesConsistency.model String String Nat).admissible
      ⟨assessedFacts cut,cut,hearing.seen,()⟩) : supportedAt cut balance := by
  apply (observed_positive_witness hearing [] [] [] bothDates true (assessedFacts cut) surviving _ member positive valid).2
  apply (chronology_remaining ..).mpr
  change surviving ∈ matchingOrders hearing [] [] bothDates true assessmentFile ∧ _
  exact ⟨by repeat' first | apply List.Mem.head | apply List.Mem.tail,by simp⟩

example : supportedAt (day 17) 18000 ∧ supportedAt (day 20) 13000 := by
  constructor
  · apply backed _ _ (List.Mem.head _) (by decide)
    repeat' first | apply And.intro | decide | rfl
  · apply backed _ _ (List.Mem.tail _ (List.Mem.head _)) (by decide)
    repeat' first | apply And.intro | decide | rfl

private def settledFile (lastPayment : Nat) : Damages.File String String :=
  {assessmentFile with receipts := assessmentFile.receipts ++
    [⟨assessmentFile.ref,"остаток","рубль",day 20,day 20,.paidDamages,lastPayment⟩]}

private def compareLoss (c : Case String) (file : Damages.File String String) := do
  let full ← file.award (some ⟨file.ref,.liable⟩) (day 20) hearing.seen (fun _ n => n)
  let result ← observe c (choose false) 20 30 file
  return (full.damages,result)

example : compareLoss paintingCase assessmentFile = .ok (13000,.inr (.extinguished,0,0)) := rfl
example : compareLoss sellerRisk (settledFile 13000) = .ok (0,.inr (.riskRemains,0,0)) := rfl
example : compareLoss sellerRisk (settledFile 14000) = .ok (0,.inr (.riskRemains,0,0)) := rfl
example : compareLoss sellerRisk (settledFile 12999) = .ok (1,.inr (.riskRemains,0,1)) := rfl

private def otherMeans : Case String := {sellerRisk with
  loss := {sellerRisk.loss with means := {sellerRisk.loss.means with throughOthers := .decided true (day 1)}}}

private def act : PublicAct.Ban String :=
  let yes := ClaimTransfer.Statutory.Evidence.decided true (day 1)
  let no := ClaimTransfer.Statutory.Evidence.decided false (day 1)
  {id := "запрет",issuer := ⟨.state,"орган","казна"⟩,target := otherMeans.loss.target,
   issued := day 12,starts := otherMeans.loss.when,binding := yes,prevents := yes,
   legalAlternative := otherMeans.loss.means.throughOthers,causedByDebtorWrong := no,
   agreementExcludesRevival := no,natureExcludesRevival := no}

private def routes : ChoiceOrderFields.Hearing String := {hearing with caseFile := otherMeans}
private def routeRecord : Surety.Moment × Position := (day 20,.assessed .stillPossible 1 0)

example : atDate routes surviving (day 20) true assessmentFile = routeRecord.2 := rfl

private theorem routeValid : (AlternativePerformanceConsistency.model String).admissible
    ⟨⟨otherMeans.book false,otherMeans.loss,act⟩,day 20,routes.seen,()⟩ := by
  repeat' apply And.intro
  all_goals first | rfl | refine ⟨_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

example : ∃ r legal, Composition.Witness (AlternativePerformanceConsistency.model String)
    ⟨⟨otherMeans.book false,otherMeans.loss,act⟩,day 20,routes.seen,()⟩ (r,legal) ∧
    legal.status = .unaffected ∧ r.inKind = .ok 1 := by
  have admitted : (FullDamagesConsistency.model String String Nat).admissible
      ⟨assessedFacts (day 20),day 20,routes.seen,()⟩ := by
    repeat' first | apply And.intro | decide | rfl
  have seq : surviving ∈ ChoiceLossOrder.orders ([] : routes.Constraints) := by
    repeat' first | apply List.Mem.head | apply List.Mem.tail
  have live : surviving ∈ ParagraphReview.remaining (ChoiceLossOrder.orders [])
      (chronologyCheck routes [] [] [] [routeRecord] true assessmentFile) := by
    apply (chronology_remaining routes [] [] [] [routeRecord] true assessmentFile surviving).mpr
    refine ⟨(matching_exact routes [] [] [routeRecord] true assessmentFile surviving).mpr ⟨(ChoiceLossOrder.orders_exact [] surviving).mp seq,?_⟩,by simp⟩
    intro item member
    have eq : item = routeRecord := by simpa using member
    subst item
    rfl
  obtain ⟨_,_,_,r,legal,_,_,w,status,units,_⟩ := observed_alternative routes [] [] [] [routeRecord] true
    (assessedFacts (day 20)) surviving act live (List.Mem.head _) admitted routeValid
  exact ⟨r,legal,w,status,units⟩

private def actReview (subjects : List (Option Bool)) (obs : List (Surety.Moment × Position))
    (position : ActPosition) := ParagraphConflict.core (ChoiceLossOrder.orders []) (fun o =>
      withAct routes act [(day 20,position)] o (chronologyCheck routes [] [] subjects obs true assessmentFile o))

#guard (actReview [] [routeRecord] (.assessed .unaffected)).isNone
example : actReview [some true] [] (.assessed .unaffected) = some [⟨.termination,10⟩,⟨.notion,3⟩] := rfl
example : actReview [] [routeRecord] .otherTarget = some [⟨.termination,10⟩,⟨.liability,0⟩] := rfl
example : actReview [] [] (.assessed .extinguished) = some [⟨.termination,10⟩] := rfl
#guard (actReview [none] [] .choiceOpen).isNone

example : actAt routes surviving {act with legalAlternative := .pending} (day 20) =
    .issue (.factNeeded act.id) := rfl
example : actAt routes surviving act (day 14) = .issue .chronology := rfl

private def availableCase : Case String := {paintingCase with
  loss := {paintingCase.loss with means := ⟨.decided true (day 1),.decided false (day 1),.decided false (day 1)⟩}}

private def liftingHearing : ChoiceOrderFields.Hearing String := {hearing with caseFile := availableCase}

private def liftedAct : PublicAct.Ban String := {act with
  legalAlternative := .decided false (day 1), lift := some ⟨.repealed,⟨20,1⟩,.decided true (day 20)⟩}

private def liftingBooks : List (Surety.Moment × BookPosition) :=
  [(day 20,.assessed (some .extinguished) 0 0),(⟨20,1⟩,.assessed (some .restored) 1 1)]

#guard !(matchingBooks liftingHearing [] [] [(⟨20,1⟩,.assessed .stillPossible 1 0)] true assessmentFile liftedAct liftingBooks).isEmpty
#guard (matchingBooks liftingHearing [] [] [(⟨20,1⟩,.assessed .stillPossible 1 0)] true assessmentFile liftedAct
  (liftingBooks ++ [(⟨20,1⟩,.assessed (some .restored) 1 0)])).isEmpty
example : booksAt liftingHearing surviving {liftedAct with causedByDebtorWrong := .decided true (day 1)} (day 20) =
    .assessed (some .retainedForWrongdoing) 1 0 := rfl
example : booksAt liftingHearing surviving {liftedAct with agreementExcludesRevival := .decided true (day 1)} ⟨20,1⟩ =
    .assessed (some .excludedByTermsOrNature) 0 0 := rfl

private def laterLift : PublicAct.Ban String := {liftedAct with
  id := "второй запрет",lift := some ⟨.repealed,day 22,.decided true (day 22)⟩}

example : booksAt liftingHearing surviving liftedAct ⟨20,1⟩ [laterLift] =
    .assessed (some .restored) 0 0 := rfl
example : booksAt liftingHearing surviving laterLift ⟨20,1⟩ [liftedAct] =
    .assessed (some .extinguished) 0 0 := rfl
example : booksAt liftingHearing surviving liftedAct (day 22) [laterLift,liftedAct] =
    .assessed (some .restored) 1 1 := rfl
example : booksAt liftingHearing surviving liftedAct (day 22) [{laterLift with id := liftedAct.id}] =
    .issue (.conflictingEntry liftedAct.id) := rfl

private def twoLifts : List (Surety.Moment × BookPosition) :=
  [(day 20,.assessed (some .extinguished) 0 0),(⟨20,1⟩,.assessed (some .restored) 0 0),
   (day 22,.assessed (some .restored) 1 1)]

#guard !(matchingBooks liftingHearing [] [] [(day 22,.assessed .stillPossible 1 0)]
  true assessmentFile liftedAct twoLifts [laterLift]).isEmpty
#guard (matchingBooks liftingHearing [] [] [] true assessmentFile liftedAct liftingBooks [laterLift]).isEmpty

private def compareRegisters (left right : List (PublicAct.Ban String)) (cut : Surety.Moment) := do
  let base := liftingHearing.caseFile.book false
  let first ← PublicAct.project base left cut liftingHearing.seen
  let second ← PublicAct.project base right cut liftingHearing.seen
  return PublicActRegister.differences first second

example : compareRegisters [liftedAct,laterLift] [laterLift,liftedAct,laterLift] ⟨20,1⟩ = .ok [] := rfl
example : compareRegisters [liftedAct,laterLift] [liftedAct] ⟨20,1⟩ =
    .ok [(laterLift.id,some .extinguished,none)] := rfl
example : compareRegisters [liftedAct] [{liftedAct with lift := none}] ⟨20,1⟩ =
    .ok [(liftedAct.id,some .restored,some .extinguished)] := rfl
example : compareRegisters [liftedAct] [{liftedAct with lift := none}] (day 19) = .ok [] := rfl

/-- Две версии запрета с одним идентификатором действуют на разные объёмы
поставки. Одинаковый статус допускает разные остатки. -/
private def shipment : Discharge.Book String String :=
  let k := liftedAct.target
  let ref := Damages.Ref.mk k.contract k.duty "отгрузка" k.debtor k.creditor (day 5)
  {duties := [⟨{schedule := ⟨ref,day 1,2,[⟨day 5,2⟩],[],day 40⟩},true⟩]}

private def partialBanBalances := do
  let book := shipment
  let k := liftedAct.target
  let cut := day 19
  let seen := day 30
  let whole ← PublicAct.project book [liftedAct] cut seen
  let part ← PublicAct.project book [{liftedAct with extent := .part ⟨0,1⟩}] cut seen
  return (PublicActRegister.differences whole part,← whole.legal.remaining k cut seen,← part.legal.remaining k cut seen)

example : partialBanBalances = .ok ([],0,1) := rfl

private def firstUnit := {liftedAct with extent := .part ⟨0,1⟩}
private def secondUnit := {liftedAct with extent := .part ⟨1,2⟩}

private def unitComparison (left right : PublicAct.Ban String) (cut : Surety.Moment) :=
  PublicActPortions.compare shipment [left] [right] liftedAct.target .whole cut (day 30)

private def shipmentBalance (ban : PublicAct.Ban String) := do
  let r ← PublicAct.project shipment [ban] (day 19) (day 30)
  return (← r.legal.remaining ban.target r.cut r.asOf,← r.performance.remaining ban.target r.cut r.asOf)

example : shipmentBalance firstUnit = .ok (1,1) ∧ shipmentBalance secondUnit = .ok (1,1) := ⟨rfl,rfl⟩
example : unitComparison firstUnit secondUnit (day 19) = .ok ([],
    [⟨⟨1,2⟩,(true,true),(false,false)⟩,⟨⟨0,1⟩,(false,false),(true,true)⟩]) := rfl
example : unitComparison firstUnit secondUnit ⟨20,1⟩ = .ok ([],[]) := rfl
example : unitComparison firstUnit {firstUnit with causedByDebtorWrong := .decided true (day 1)} (day 19) =
    .ok ([(firstUnit.id,some .extinguished,some .retainedForWrongdoing)],
         [⟨⟨0,1⟩,(false,false),(true,false)⟩]) := rfl

private def counterKey : Discharge.Target String String :=
  let k := liftedAct.target
  ⟨"встречная поставка","возврат",k.creditor,k.debtor⟩

private def mutualShipment : Discharge.Book String String :=
  let k := counterKey
  let ref := Damages.Ref.mk k.contract k.duty "возврат" k.debtor k.creditor (day 5)
  let d : Discharge.Duty String String :=
    ⟨{schedule := ⟨ref,day 1,2,[⟨day 5,2⟩],[],day 40⟩},true⟩
  {shipment with duties := d :: shipment.duties}

private def goodsNotice (date : Nat) : Setoff.Notice String :=
  let claim (k : Discharge.Target String String) : Setoff.Claim String :=
    {target := k,subject := .goods "зерно" "первый сорт" "тонна",term := .dated [⟨day 5,2⟩]}
  {id := "зачёт поставок",active := claim counterKey,passive := claim liftedAct.target,
   declarant := counterKey.creditor,recipient := counterKey.debtor,delivery := .received date,
   compatibleFrom := some (day date)}

private def goodsSettlement (act : PublicAct.Ban String) (date : Nat) := do
  let t := day date
  let n := goodsNotice date
  let (books,posted) ← PublicActSetoff.settle mutualShipment [act] [n] t
  let entries := posted.entries.map (fun (m : Setoff.Match) => (m.activePart,m.passivePart))
  return (← books.legal.remaining n.passive.target t t,← books.performance.remaining n.passive.target t t,
    posted.applied n.id,entries,← posted.book.remaining n.active.target t t,← posted.book.remaining n.passive.target t t)

example : goodsSettlement firstUnit 19 = .ok (1,1,1,[(⟨0,1⟩,⟨1,2⟩)],1,0) := rfl
example : goodsSettlement secondUnit 19 = .ok (1,1,1,[(⟨0,1⟩,⟨0,1⟩)],1,0) := rfl
example : goodsSettlement liftedAct 19 = .ok (0,0,0,[],2,0) := rfl
example : goodsSettlement liftedAct 21 = .ok (2,2,2,[(⟨0,2⟩,⟨0,2⟩)],0,0) := rfl

example : goodsSettlement {liftedAct with causedByDebtorWrong := .decided true (day 1)} 19 =
    .ok (2,0,2,[(⟨0,2⟩,⟨0,2⟩)],0,0) := rfl

private def firstDeclaration := goodsNotice 19
private def secondDeclaration := {goodsNotice 21 with id := "зачёт после отмены"}

private def twoDeclarations (ns : List (Setoff.Notice String)) (seen : Surety.Moment) := do
  let (_,posted) ← PublicActSetoff.settle mutualShipment [firstUnit] ns seen
  return posted.entries.map (fun (m : Setoff.Match) => (m.declaration,m.effective,m.activePart,m.passivePart))

private def laterHistory (cut : Surety.Moment) := do
  let seen := day 21
  let (_,posted) ← PublicActSetoff.settle mutualShipment [firstUnit] [firstDeclaration,secondDeclaration] seen
  return (← PublicActSetoff.openAfter posted counterKey .whole cut seen,
    ← PublicActSetoff.openAfter posted firstUnit.target .whole cut seen)

example : twoDeclarations [firstDeclaration,secondDeclaration] (day 19) =
    .ok [(firstDeclaration.id,day 19,⟨0,1⟩,⟨1,2⟩)] := rfl
example : twoDeclarations [firstDeclaration,secondDeclaration] (day 21) =
    .ok [(firstDeclaration.id,day 19,⟨0,1⟩,⟨1,2⟩),(secondDeclaration.id,day 21,⟨1,2⟩,⟨0,1⟩)] := rfl
example : twoDeclarations [secondDeclaration,firstDeclaration,firstDeclaration] (day 21) =
    twoDeclarations [firstDeclaration,secondDeclaration] (day 21) := rfl
example : laterHistory (day 19) = .ok ([⟨1,2⟩],[]) := rfl
example : laterHistory ⟨20,1⟩ = .ok ([⟨1,2⟩],[⟨0,1⟩]) := rfl
example : laterHistory (day 21) = .ok ([],[]) := rfl

end Obligations.Audit.ChoiceLossDamages
