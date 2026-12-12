import Audit.DeliveryRoster

namespace Obligations.Audit.DeliveryParagraphs.Review
open Consistency InKindConsistency Damages.IndividualDelivery

/-- Наша реконструкция. В одном реестре могут быть требования без
судебного дела и несколько судебных дел по одному требованию. -/
structure Archive (J K P A : Type) where
  roster : Roster K P A
  claim : J → Claim K P A
  hearing : J → DeliveryLossHistory K P A

abbrev Result (K P A : Type) := (DeliveryOutcome A × (Damages.Loss × Nat)) × CourtAccount K P
abbrev Joint (J K P A : Type) := ReviewedLedger K P × (J → Result K P A)
abbrev Input (J K P A : Type) := Assessment (Archive J K P A) Unit

variable {J K P A : Type} [DecidableEq K] [DecidableEq P] [DecidableEq A]

def register (a : Input J K P A) : Assessment (Roster K P A) Unit :=
  ⟨a.history.roster,a.cut,a.knownThrough,()⟩

def hearing (a : Input J K P A) (j : J) : Assessment (DeliveryLossHistory K P A) Unit :=
  ⟨a.history.hearing j,a.cut,a.knownThrough,()⟩

def domain (give : Right → K → Option A) (a : Input J K P A) : Prop :=
  reviewedDomain give (register a) ∧
  ∀ j, let c := a.history.claim j
    let h := a.history.hearing j
    c ∈ a.history.roster.claims ∧ c.thing = a.history.roster.thing ∧
    c.matter.performance = h.delivery.hearing ∧ c.matter.file.ref = h.loss.file.ref ∧
    (deliveryLossModel K P A).admissible (hearing a j)

def sameJudgment (a : Input J K P A) (judgment : J → K) (j k : J) :=
  (a.history.claim j).matter.file.ref = (a.history.claim k).matter.file.ref ∧ judgment j = judgment k

def agree (judgment : J → K) (a : Input J K P A) (o : Joint J K P A) : Prop :=
  (∀ j, let c := a.history.claim j
    let loss := (o.2 j).1.2
    o.1 c.matter.file.ref = some (.ok (.ok loss)) ∧
    (loss.2 = 0 ∨ c.matter.file.market.currency = (a.history.hearing j).loss.file.market.currency)) ∧
  ∀ j k, sameJudgment a judgment j k → (o.2 j).2 = (o.2 k).2

def part (give : Right → K → Option A) (judgment : J → K) :
    Option J → Family.Part (Archive J K P A) Unit (Joint J K P A)
  | none => Family.part (reviewedModel give) ⟨Archive.roster,id⟩ Prod.fst
  | some j => Family.part (settledDeliveryModel K P A (judgment j))
      ⟨fun h => h.hearing j,id⟩ (fun o => o.2 j)

def model {P : Type} [DecidableEq P] (give : Right → K → Option A) (judgment : J → K) :=
  Family.model (part (P := P) give judgment) (domain give) (agree judgment)

theorem witness_iff (give : Right → K → Option A) (judgment : J → K) (a : Input J K P A)
    (o : Joint J K P A) :
    Composition.Witness (model give judgment) a o ↔
      agree judgment a o ∧ Composition.Witness (reviewedModel give) (register a) o.1 ∧
      ∀ j, Composition.Witness (settledDeliveryModel K P A (judgment j)) (hearing a j) (o.2 j) := by
  rw [model,Family.witness_iff]
  constructor
  · exact fun ⟨ok,w⟩ => ⟨ok,w none trivial,fun j => w (some j) trivial⟩
  · rintro ⟨ok,w,cases⟩
    refine ⟨ok,?_⟩
    intro i _
    cases i with
    | none => exact w
    | some j => exact cases j

theorem unique (give : Right → K → Option A) (judgment : J → K) (a : Input J K P A)
    (valid : domain give a) (x y : Joint J K P A)
    (left : Composition.Witness (model give judgment) a x)
    (right : Composition.Witness (model give judgment) a y) : x = y := by
  obtain ⟨_,l,ls⟩ := (witness_iff ..).mp left
  obtain ⟨_,r,rs⟩ := (witness_iff ..).mp right
  exact Prod.ext (((reviewed_exact give _ valid.1 _).mp l).trans ((reviewed_exact give _ valid.1 _).mp r).symm)
    (funext fun j => settled_delivery_unique _ _ _ _ (ls j) (rs j))

def valuation (a : Input J K P A) (j : J) :=
  FullDamagesFiles.position (a.history.hearing j).loss.file a.cut a.knownThrough

def account (a : Input J K P A) (judgment : J → K) (j : J) :=
  courtEntry (a.history.hearing j) (judgment j) a.cut a.knownThrough

theorem local_values (give : Right → K → Option A) (judgment : J → K) (a : Input J K P A)
    (valid : domain give a) (j : J) (o : Result K P A)
    (w : Composition.Witness (settledDeliveryModel K P A (judgment j)) (hearing a j) o) :
    valuation a j = .ok o.1.2 ∧ account a judgment j = o.2 := by
  obtain ⟨base,paid,_⟩ := (Composition.witness_iff ..).mp w
  obtain ⟨_,loss,_⟩ := (Composition.witness_iff ..).mp base
  have full := (valid.2 j).2.2.2.2.2
  obtain ⟨admitted,iff⟩ := FullDamagesFiles.legacy_exact
    ⟨(a.history.hearing j).loss,a.cut,a.knownThrough,()⟩ full Prod.mk o.1.2
  exact ⟨((FullDamagesFiles.witness_exact _ admitted _).mp (iff.mp loss)).symm,
    (paid.2 () () _ rfl).symm⟩

def matchesLoss (a : Input J K P A) (j : J) : Prop :=
  let c := a.history.claim j
  ∃ loss, valuation a j = .ok loss ∧ reviewedRow (register a) c = .ok (.ok loss) ∧
    (loss.2 = 0 ∨ c.matter.file.market.currency = (a.history.hearing j).loss.file.market.currency)

def matchesCourt (a : Input J K P A) (judgment : J → K) : Prop :=
  ∀ j k, sameJudgment a judgment j k → account a judgment j = account a judgment k

/-- Критерий использует только расчёты по документам. Даже при совпадении
остатков суммы реального ущерба и упущенной выгоды проверяются отдельно. -/
theorem joint_iff (give : Right → K → Option A) (judgment : J → K) (a : Input J K P A)
    (valid : domain give a) :
    (∃ o, Composition.Witness (model give judgment) a o) ↔
      (∀ j, matchesLoss a j) ∧ matchesCourt a judgment := by
  have row (j : J) : reviewedLedger (register a) (a.history.claim j).matter.file.ref =
      some (reviewedRow (register a) (a.history.claim j)) := by
    obtain ⟨mem,thing,_⟩ := valid.2 j
    simp [reviewedLedger,(valid.1.2 _ mem thing).1]
  constructor
  · rintro ⟨o,w⟩
    obtain ⟨⟨rows,court⟩,ledger,each⟩ := (witness_iff ..).mp w
    have eq := (reviewed_exact give _ valid.1 _).mp ledger
    constructor
    · intro j
      obtain ⟨read,currency⟩ := rows j
      rw [eq,row] at read
      exact ⟨_,(local_values give judgment a valid j _ (each j)).1,Option.some.inj read,currency⟩
    · intro j k same
      rw [(local_values give judgment a valid j _ (each j)).2,
        (local_values give judgment a valid k _ (each k)).2,court j k same]
  · rintro ⟨rows,court⟩
    have localJoint (j : J) := settled_delivery_realizable (judgment j) (hearing a j)
      ((settled_domain ..).mpr (valid.2 j).2.2.2.2)
    let results := fun j => (localJoint j).choose
    have each (j : J) := (localJoint j).choose_spec
    have read (j : J) := local_values give judgment a valid j (results j) (each j)
    refine ⟨(reviewedLedger (register a),results),(witness_iff ..).mpr
      ⟨⟨?_,?_⟩,(reviewed_exact give _ valid.1 _).mpr rfl,each⟩⟩
    · intro j
      obtain ⟨loss,h,record,currency⟩ := rows j
      have value := Except.ok.inj (h.symm.trans (read j).1)
      subst loss
      exact ⟨(row j).trans (congrArg some record),currency⟩
    · intro j k same
      exact (read j).2.symm.trans ((court j k same).trans (read k).2)

def checkLoss (a : Input J K P A) (j : J) : Bool :=
  let c := a.history.claim j
  match valuation a j, reviewedRow (register a) c with
  | .ok (x,n), .ok (.ok (y,m)) =>
    x.actual == y.actual && x.profit == y.profit && x.restored == y.restored &&
    x.furtherReduction404 == y.furtherReduction404 && n == m &&
    (n == 0 || c.matter.file.market.currency == (a.history.hearing j).loss.file.market.currency)
  | _,_ => false

theorem check_loss_iff (a : Input J K P A) (j : J) :
    checkLoss a j = true ↔ matchesLoss a j := by
  cases v : valuation a j with
  | error => simp [checkLoss,matchesLoss,v]
  | ok x =>
    obtain ⟨⟨b,c,d,e⟩,n⟩ := x
    cases row : reviewedRow (register a) (a.history.claim j) with
    | error => simp [checkLoss,matchesLoss,v,row]
    | ok pos =>
      cases pos with
      | error => simp [checkLoss,matchesLoss,v,row]
      | ok y =>
        obtain ⟨⟨f,g,h,i⟩,m⟩ := y
        simp [checkLoss,matchesLoss,v,row,and_assoc]
        rw [eq_comm (a := b),eq_comm (a := c),eq_comm (a := d),eq_comm (a := e),eq_comm (a := n) (b := m)]

def figures (x : CourtAccount K P) : Option (Nat × Nat × Nat × Option (P × P × Content (K × Nat))) :=
  x.toOption.map fun b => (b.accrued,b.credited,b.unpaid,b.duty.map fun d => (d.debtor,d.creditor,d.content))

private theorem account_error (give : Right → K → Option A) (judgment : J → K) (a : Input J K P A)
    (valid : domain give a) (j : J) (e) (err : account a judgment j = .error e) :
    e = .exceedsAccrued a.cut := by
  unfold account at err
  rw [court_entry_from_rows _ _ _ _ (valid.2 j).2.2.2.2] at err
  split at err
  · cases err
  · exact Except.error.inj err.symm

theorem figures_iff (give : Right → K → Option A) (judgment : J → K) (a : Input J K P A)
    (valid : domain give a) (j k : J) :
    figures (account a judgment j) = figures (account a judgment k) ↔
      account a judgment j = account a judgment k := by
  cases l : account a judgment j with
  | error e =>
    cases r : account a judgment k with
    | error f => rw [account_error give judgment a valid j e l,account_error give judgment a valid k f r]; simp
    | ok => simp [figures,Except.toOption]
  | ok x =>
    cases r : account a judgment k with
    | error => simp [figures,Except.toOption]
    | ok y =>
      obtain ⟨_,_,_,d⟩ := x
      obtain ⟨_,_,_,f⟩ := y
      cases d <;> cases f <;> simp [figures,Except.toOption]
      case some.some d f => cases d; cases f; simp

inductive Conflict (J : Type) where
  | loss (j : J)
  | court (j k : J)

/-- Проверка конечного перечня не требует выбора свидетелей в Lean. -/
def conflicts (a : Input J K P A) (judgment : J → K) (indices : List J) : List (Conflict J) :=
  (indices.filter (fun j => !checkLoss a j)).map Conflict.loss ++
  indices.bind fun j => (indices.filter fun k =>
    (a.history.claim j).matter.file.ref == (a.history.claim k).matter.file.ref &&
    judgment j == judgment k && figures (account a judgment j) != figures (account a judgment k)).map
      (Conflict.court j)

theorem conflicts_clear (give : Right → K → Option A) (judgment : J → K) (a : Input J K P A)
    (valid : domain give a) (indices : List J) (covers : ∀ j, j ∈ indices) :
    conflicts a judgment indices = [] ↔ ∃ o, Composition.Witness (model give judgment) a o := by
  rw [joint_iff give judgment a valid]
  have empty (xs : List (Conflict J)) : xs = [] ↔ ∀ x, x ∉ xs := by
    cases xs with
    | nil => simp
    | cons h t => exact ⟨by simp,fun all => False.elim (all h (.head _))⟩
  rw [empty]
  have append (x : Conflict J) (l r : List (Conflict J)) : x ∈ l ++ r ↔ x ∈ l ∨ x ∈ r := by
    induction l with
    | nil => simp
    | cons h t ih => simp [List.mem_cons,ih,or_assoc]
  have flat (x : Conflict J) (l : List J) (f : J → List (Conflict J)) :
      x ∈ l.bind f ↔ ∃ j ∈ l, x ∈ f j := by
    induction l with
    | nil => simp [List.bind]
    | cons h t ih =>
      change x ∈ f h ++ t.bind f ↔ _
      rw [append,ih]
      simp only [List.mem_cons]
      constructor
      · rintro (m | ⟨j,hj,m⟩)
        · exact ⟨h,.inl rfl,m⟩
        · exact ⟨j,.inr hj,m⟩
      · rintro ⟨j,rfl | hj,m⟩
        · exact .inl m
        · exact .inr ⟨j,hj,m⟩
  simp only [conflicts,append,List.mem_map,flat,List.mem_filter,covers,true_and,
    Bool.not_eq_true',Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
  constructor
  · intro clear
    constructor
    · intro j
      apply (check_loss_iff ..).mp
      cases h : checkLoss a j with
      | true => rfl
      | false => exact False.elim (clear _ (.inl ⟨j,h,rfl⟩))
    · intro j k same
      apply (figures_iff give judgment a valid j k).mp
      exact Classical.byContradiction fun diff => clear _ (.inr ⟨j,k,⟨same,diff⟩,rfl⟩)
  · rintro ⟨loss,court⟩ _ (⟨j,bad,_⟩ | ⟨j,k,⟨same,diff⟩,_⟩)
    · rw [(check_loss_iff ..).mpr (loss j)] at bad
      cases bad
    · exact diff (congrArg figures (court j k same))

/-- Достаточные условия по первичным данным. Для совпадающих ключей
не требуется тождество записей о начислении за весь период. -/
def shared (give : Right → K → Option A) (judgment : J → K) (a : Input J K P A) :=
  domain give a ∧
  (∀ j, reviewedFile (register a) (a.history.claim j) = .ok (a.history.hearing j).loss.file) ∧
  ∀ j k, sameJudgment a judgment j k →
    let l := a.history.hearing j
    let r := a.history.hearing k
    l.delivery.record.accrued a.cut.day = r.delivery.record.accrued a.cut.day ∧
    ∀ row ∈ l.loss.entries, row.credit = .paidCourtAward (judgment j) →
      l.delivery.record.accrued row.when.day = r.delivery.record.accrued row.when.day

def sharedModel {P : Type} [DecidableEq P] (give : Right → K → Option A) (judgment : J → K) :=
  Family.model (part (P := P) give judgment) (shared give judgment) (agree judgment)

theorem shared_realizable (give : Right → K → Option A) (judgment : J → K) :
    JointlyRealizable (sharedModel (P := P) give judgment) := by
  rintro a ⟨valid,files,dates⟩
  apply (joint_iff give judgment a valid).mpr
  have filed (j : J) := (valid.2 j).2.2.2.2
  constructor
  · intro j
    obtain ⟨o,w⟩ := settled_delivery_realizable (judgment j) (hearing a j) ((settled_domain ..).mpr (filed j))
    have value := (local_values give judgment a valid j o w).1
    refine ⟨_,value,?_,.inr ?_⟩
    · unfold reviewedRow
      rw [files j]
      exact congrArg Except.ok value
    · have h := files j
      unfold reviewedFile at h
      split at h
      · rcases (register a).history.electedFile_source _ _ _ _ h with eq | eq <;> rw [eq] <;> rfl
      · rw [← Except.ok.inj h]
        unfold lossFile
        split <;> rfl
  · intro j k same
    have entry (i : J) := valid.1.2 _ (valid.2 i).1 (valid.2 i).2.1
    have first := (entry j).1
    rw [same.1,(entry k).1] at first
    have claim : a.history.claim k = a.history.claim j := (List.cons.inj first).1
    have second := files k
    rw [claim,files j] at second
    obtain ⟨cut,rows⟩ := dates j k same
    unfold account
    rw [← same.2]
    exact court_entries_same_dates _ _ _ _ _ (filed j) (filed k) (Except.ok.inj second) cut rows

/-- Дело, связанное с судебной оценкой потерь, требует определённого
денежного результата. Для остальных требований пробелы остаются видимы. -/
theorem linked_award (give : Right → K → Option A) (judgment : J → K) (a : Input J K P A)
    (valid : domain give a) (o : Joint J K P A)
    (joint : Composition.Witness (model give judgment) a o) (j : J) :
    let c := a.history.claim j
    let loss := (o.2 j).1.2
    rosterResult a.history.roster a.cut a.knownThrough c.matter.file.ref =
      .ok (FullDamagesFiles.payment (a.history.hearing j).loss.file Prod.mk loss) ∧
    ¬ (model give judgment).gap a ⟨none,c⟩ := by
  intro c loss
  obtain ⟨⟨rows,_⟩,ledger,_⟩ := (witness_iff ..).mp joint
  obtain ⟨mem,thing,_,ref,_⟩ := valid.2 j
  obtain ⟨row,read,paid⟩ := ledger.2 () c _ ⟨mem,thing,rfl⟩
  obtain ⟨eq,currency⟩ := rows j
  have same := Option.some.inj (read.symm.trans eq)
  subst row
  have award : rosterResult a.history.roster a.cut a.knownThrough c.matter.file.ref =
      .ok (FullDamagesFiles.payment c.matter.file Prod.mk loss) := paid
  constructor
  · rw [award]
    change c.matter.file.ref = (a.history.hearing j).loss.file.ref at ref
    change loss.2 = 0 ∨ c.matter.file.market.currency = (a.history.hearing j).loss.file.market.currency at currency
    rcases currency with zero | unit
    · simp [FullDamagesFiles.payment,Money.paymentDuty,ref,zero]
    · simp [FullDamagesFiles.payment,ref,unit]
  · intro gap
    obtain ⟨e,bad⟩ := (reviewed_gap_iff give _ valid.1 c mem thing).mp gap.2
    exact absurd (award.symm.trans bad) (by simp)

theorem court_gap (give : Right → K → Option A) (judgment : J → K) (a : Input J K P A)
    (valid : domain give a) (o : Joint J K P A)
    (joint : Composition.Witness (model give judgment) a o) (j : J) :
    (model give judgment).gap a ⟨some j,.inr ()⟩ ↔ (o.2 j).2 = .error (.exceedsAccrued a.cut) := by
  have w := ((witness_iff ..).mp joint).2.2 j
  rw [← (local_values give judgment a valid j _ w).2]
  exact and_iff_right trivial |>.trans
    (court_entry_gap (hearing a j) (judgment j) (valid.2 j).2.2.2.2)

namespace Test
def give : Right → String → Option String := fun _ _ => some "передать станок"
def act : Bool → String := fun _ => "акт 1"
def sample (early omit : Bool) : Input Bool String String String :=
  let h := partialCourtCase.history
  let ref := h.loss.file.ref
  let file := if omit then {h.loss.file with receipts := []} else h.loss.file
  let c : Claim String String String := {
    thing := "станок № 8", right := .real .ownership, applicable := .decided true ⟨6,0⟩,
    arose := .exact ⟨1,0⟩ ⟨1,0⟩, matter := {
      contract := ref.contract, principalDuty := ref.duty, performance := h.delivery.hearing,
      breach := ⟨ref,.liable⟩, failure := .total, understood := .pending, coversPerformance := .pending,
      file, sanction := {ref,currency := "рубль",throughDay := 12,incident :=
        ⟨ref.duty,ref.debtor,ref.creditor,.contract,fun _ => none,fun _ => .liable⟩}}}
  let r : Roster String String String := {
    thing := c.thing, debtor := ref.debtor, completeThrough := partialCourtCase.knownThrough,
    initial := .debtor, claims := [c]}
  ⟨⟨r,fun _ => c,fun i => if early && i then earlyCourtCase.history else h⟩,
    partialCourtCase.cut,partialCourtCase.knownThrough,()⟩

theorem valid (early omit : Bool) : domain give (sample early omit) := by
  constructor
  · refine ⟨rfl,?_⟩
    intro c mem _
    change c ∈ [(sample early omit).history.claim false] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    subst c
    cases omit <;> exact ⟨rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,.plain rfl rfl rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  · intro j
    have delivery : (deliveryModel String String String).admissible
        ⟨partialCourtCase.history.delivery,partialCourtCase.cut,partialCourtCase.knownThrough,()⟩ := by
      refine ⟨⟨by decide,by decide⟩,rfl,⟨by decide,by decide,by decide⟩,?_⟩
      intro day lo hi
      change 10 ≤ day at lo
      change day < 20 at hi
      change (Surety.Moment.mk day 24).before ⟨1,0⟩ = false ∧
        (Surety.Moment.mk 20 24).before ⟨day,24⟩ = false ∧ (Surety.Moment.mk 20 24).before ⟨day,24⟩ = false
      simp [Surety.Moment.before] <;> omega
    cases early <;> cases j <;> cases omit <;>
      exact ⟨.head _,rfl,rfl,rfl,delivery,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem covers (i : Bool) : i ∈ [false,true] := by cases i <;> simp [List.mem_cons]

theorem shared_example : shared give act (sample false false) := by
  refine ⟨valid false false,?_,?_⟩
  · intro j
    cases j <;> rfl
  · intro j k _
    cases j <;> cases k <;> exact ⟨rfl,fun _ _ _ => rfl⟩

theorem matched : ∃ o, Composition.Witness (model give act) (sample false false) o :=
  (conflicts_clear give act _ (valid false false) _ covers).mp rfl

theorem payment_date_conflict :
    conflicts (sample true false) act [false,true] = [.court false true,.court true false] ∧
    ¬ ∃ o, Composition.Witness (model give act) (sample true false) o := by
  refine ⟨rfl,fun w => ?_⟩
  have bad := (conflicts_clear give act _ (valid true false) _ covers).mpr w
  change [Conflict.court false true,.court true false] = [] at bad
  cases bad

theorem omitted_payment_conflict :
    conflicts (sample false true) act [false,true] = [.loss false,.loss true] ∧
    ¬ ∃ o, Composition.Witness (model give act) (sample false true) o := by
  refine ⟨rfl,fun w => ?_⟩
  have bad := (conflicts_clear give act _ (valid false true) _ covers).mpr w
  change [Conflict.loss false,.loss true] = [] at bad
  cases bad
/-- Два одинаковых сообщения о преждевременной оплате согласуются.
Сама оплата остаётся открытым вопросом. -/
theorem early_gap :
    let a := sample true false
    let b : Input Bool String String String :=
      ⟨⟨a.history.roster,fun _ => a.history.claim true,fun _ => a.history.hearing true⟩,
        a.cut,a.knownThrough,()⟩
    let m := model give act (P := String)
    (∃ o, Composition.Witness m b o) ∧ m.gap b ⟨some true,.inr ()⟩ := by
  intro a b m
  have good : domain give b := ⟨(valid true false).1,fun _ => (valid true false).2 true⟩
  exact ⟨(conflicts_clear give act b good _ covers).mp rfl,
    trivial,rfl⟩

end Test

/-- Один и тот же исход используется для параграфов о выборе, суде,
убытках, зачёте платежей и прекращении исполнения. Возможность получить
вещь на срезе дополнительно требует предпочтения по реестру. -/
theorem paragraphs (give : Right → K → Option A) (judgment : J → K) (a : Input J K P A)
    (valid : domain give a) (o : Joint J K P A) (joint : Composition.Witness (model give judgment) a o)
    (j : J) (due : PerformanceTerm.Term) (calendar : PerformanceTerm.Calendar)
    (limit : ChoiceTiming.Deadline .debtor) (w : PerformanceTerm.Window) :
    let b := hearing a j
    let h := b.history.delivery
    let c := a.history.claim j
    let day := h.hearing.asOf
    let choice : Assessment (ChoiceConsistency.Inaction A) Unit :=
      ⟨⟨h.terms,due,calendar,limit⟩,⟨day,0⟩,⟨day,0⟩,()⟩
    due.schedule calendar day = .determined w → h.due = w.last →
    h.main = .pending → day < h.tender.offeredOn →
    ∃ out : DeliveryParagraphs.Outcome A,
      evaluate b (judgment j) due calendar = .ok (out,(o.2 j).2) ∧
      (∀ t, supports b choice out t) ∧
      o.1 c.matter.file.ref = some (.ok (.ok out.loss)) ∧
      (o.2 j).1 = (out.delivery,out.loss) ∧
      DeliveryOfferSequence b (judgment j) (o.2 j) ∧
      (∀ l r, DischargeReview b (judgment j) l r (o.2 j)) ∧
      ((o.2 j).2 ≠ .error (.exceedsAccrued a.cut) ↔ DatedCredits b (judgment j)) ∧
      (a.history.roster.MayObtain c give a.cut a.knownThrough ↔
        (∃ holder, a.history.roster.assess c.matter.file.ref give a.cut a.knownThrough =
          .ok (.preferred holder)) ∧ h.hearing.obligation.dueDay ≤ a.cut.day ∧
        out.delivery.remaining = 1 ∧
        (∀ e, h.hearing.obligation.history = .fulfilled e → e.day ≠ a.cut.day) ∧
        ¬ ∃ src, h.hearing.excludesCoercion src) := by
  intro b h c day choice scheduled boundary pending future
  obtain ⟨mem,_,same,_,admitted⟩ := valid.2 j
  obtain ⟨⟨rows,_⟩,_,each⟩ := (witness_iff ..).mp joint
  obtain ⟨out,payment,topics,settled,_⟩ := common_outcome b admitted (judgment j)
    due calendar limit w scheduled boundary pending future
  have eq := settled_delivery_unique (judgment j) b _ _ (each j) settled
  have dated := court_dated_offers_exact b (judgment j) admitted
  have accountEq : courtEntry b.history (judgment j) b.cut b.knownThrough = (o.2 j).2 :=
    (local_values give judgment a valid j _ (each j)).2
  rw [accountEq] at dated
  refine ⟨out,?_,topics,?_,congrArg Prod.fst eq,delivery_offer_sequence b _ admitted _ (each j),
    fun l r => delivery_discharge_paragraphs b _ l r admitted _ (each j),dated,?_⟩
  · rw [eq]
    exact (evaluate_exact b admitted (judgment j) due calendar limit w scheduled boundary pending future ..).mpr
      ⟨topics,settled⟩
  · have row := (rows j).1
    rw [eq] at row
    exact row
  · change c.matter.performance = h.hearing at same
    change c ∈ a.history.roster.claims at mem
    unfold Roster.MayObtain
    simp only [mem,true_and,same]
    exact and_congr_right (fun _ => first_hearing_at_cut b _ out settled)

end Obligations.Audit.DeliveryParagraphs.Review
