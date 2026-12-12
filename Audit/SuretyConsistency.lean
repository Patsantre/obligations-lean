import Audit.JointComposition
import Obligations.SuretyNotice

namespace Obligations.Audit.SuretyConsistency
open Surety Consistency

structure History (K P : Type) where
  terms : Terms K P
  debts : List (Debt K P)
  receipts : List (Receipt K)
  loss : Option (K × Impairment)
  hearing : Hearing K P

/-- Отдельно проверяем заключение поручительства, его предмет и предел
генерального поручительства, охватывающего будущие долги. -/
private def formed (t : Terms K P) : Prop :=
  t.debtor ≠ t.surety ∧ t.creditor ≠ t.surety ∧ t.creditor ≠ t.debtor ∧
  (t.formation = .writtenAgreement ∨ t.formation = .writtenOfferAccepted ∨ t.formation = .byLaw true) ∧
  match t.scope with
  | .specified _ => True
  | .undetermined => False
  | .allExistingAndFuture => t.formation = .byLaw true ∨ (t.business = true ∧ t.totalPaymentLimit.isSome = true)

theorem check_iff [DecidableEq P] (t : Terms K P) : t.check = .ok () ↔ formed t := by
  by_cases same : t.debtor = t.surety ∨ t.creditor = t.surety ∨ t.creditor = t.debtor
  · rcases same with eq | eq | eq <;> simp [Terms.check,formed,eq,bind,Except.bind,throw,MonadExceptOf.throw] <;> decide
  · simp only [not_or] at same
    cases f : t.formation <;> cases sc : t.scope <;>
      simp [Terms.check,formed,same,f,sc,bind,Except.bind,pure,Except.pure] <;>
      first | split <;> simp_all | skip
    all_goals cases t.totalPaymentLimit <;> simp

variable [DecidableEq K] [DecidableEq P]

private def assessed (h : History K P) (day : Nat) := h.terms.amount day h.debts h.receipts h.loss (some h.hearing)

inductive Finding (P : Type) where
  | amount (value : Except Issue Nat)
  | claim (value : Except Issue (Option (Obligation P Nat)))
  | formed (yes : Bool)

structure Outcome (P : Type) where
  ready : Prop
  surety : P
  creditor : P
  result : Except Issue Nat

def model : Model (History K P) Unit Unit (DebtorPosition × Bool) (Finding P) (Outcome P) where
  admissible a := a.knownThrough.before a.cut = false
  possible a o := let h := a.history
    (o.ready ↔ formed h.terms) ∧ o.surety = h.terms.surety ∧ o.creditor = h.terms.creditor ∧
    (∀ err, h.terms.check = .error err → o.result = .error err) ∧
    (∀ amount, o.result = .ok amount → o.ready ∧ ∀ cap, h.terms.totalPaymentLimit = some cap →
      amount ≤ cap - received h.receipts a.cut.day (fun r => r.under = some h.terms.id))
  derives a _ stance f := let h := a.history
    let hearing := some {h.hearing with debtorPosition := stance.1, contractualBan := stance.2}
    match f with
    | .formed b => b = true ↔ h.terms.check = .ok ()
    | .amount v => v = h.terms.amount a.cut.day h.debts h.receipts h.loss hearing
    | .claim v => v = h.terms.claim a.cut.day h.debts h.receipts h.loss hearing
  satisfies o _ f := match f with
    | .formed b => b = true ↔ o.ready
    | .amount v => v = o.result
    | .claim v => v = o.result.map (Money.paymentDuty o.surety o.creditor id)
  gap _ _ := False

theorem surety_realizable : JointlyRealizable (model (K := K) (P := P)) := by
  intro a _
  let h := a.history
  let day := a.cut.day
  have invalid (err : Issue) (fail : h.terms.check = .error err) : assessed h day = .error err :=
    h.terms.invalidAmount _ _ _ _ _ _ fail
  refine ⟨⟨formed h.terms,h.terms.surety,h.terms.creditor,assessed h day⟩,
    ⟨Iff.rfl,rfl,rfl,invalid,?_⟩,?_⟩
  · intro amount result
    constructor
    · cases checked : h.terms.check with
      | error err => have impossible := invalid err checked; rw [impossible] at result; contradiction
      | ok u => exact (check_iff _).mp checked
    · intro cap limited
      exact withinAgreedLimitAtHearing _ _ _ _ _ _ _ _ limited result
  · intro _ st f proof
    have unchanged := debtorCannotRemoveDefence h.terms day h.debts h.receipts h.loss h.hearing st.1 st.2
    cases f with
    | formed => exact proof.trans (check_iff _)
    | amount => exact proof.trans unchanged
    | claim v =>
      subst v
      change h.terms.claim day _ _ _ _ = (assessed h day).map _
      simp [Terms.claim,unchanged,assessed]
      cases h.terms.amount day h.debts h.receipts h.loss (some h.hearing) <;> rfl

theorem surety_compatible : Compatible (model (K := K) (P := P)) :=
  joint_implies_compatible _ surety_realizable

structure ProceedsHistory where
  balances : Balances
  available : Nat
  realizedOn : Nat

private def lawful (h : ProceedsHistory) (p : Priority) (d : Distribution) : Prop :=
  d.toCreditor + d.toSurety + d.surplus = h.available ∧
  d.toCreditor + d.remaining.originalCreditor = h.balances.originalCreditor ∧
  d.toSurety + d.remaining.surety = h.balances.surety ∧
  d.surplus = h.available - (h.balances.originalCreditor + h.balances.surety) ∧
  match p with
  | .originalFirst => d.toCreditor = min h.available h.balances.originalCreditor
  | .agreed share => d.toSurety = share

private theorem distribution_iff (h : ProceedsHistory) (p : Priority) (d : Distribution) :
    h.balances.distribute h.available p = .ok d ↔ lawful h p d := by
  obtain ⟨⟨senior,junior⟩,cash,day⟩ := h
  obtain ⟨a,b,c,⟨ra,rb⟩⟩ := d
  cases p <;> simp [Balances.distribute,lawful,pure,Except.pure,bind,Except.bind]
  all_goals split <;> simp_all <;> omega

theorem original_first_pays (h : ProceedsHistory) :
    ∃ d, h.balances.distribute h.available .originalFirst = .ok d ∧
      (0 < d.toSurety → d.remaining.originalCreditor = 0) := by
  let senior := min h.available h.balances.originalCreditor
  let junior := min (h.available - senior) h.balances.surety
  let d : Distribution := ⟨senior,junior,h.available - (senior + junior),
    ⟨h.balances.originalCreditor - senior,h.balances.surety - junior⟩⟩
  have valid : lawful h .originalFirst d := by
    dsimp [lawful,d,senior,junior]
    omega
  have ok := (distribution_iff _ _ _).mpr valid
  exact ⟨d,ok,(originalPriority _ _ _ ok).2⟩

inductive DistributionFinding where
  | posted (d : Distribution)
  | unavailable
  | paid (creditor surety : Nat)

def proceedsModel : Model ProceedsHistory Priority Unit Unit DistributionFinding (Option Distribution) where
  admissible a := a.knownThrough.before a.cut = false ∧ a.history.realizedOn ≤ a.cut.day
  possible a o := match o with
    | some d => lawful a.history a.reading d
    | none => ¬ ∃ d, lawful a.history a.reading d
  derives a _ _ f := let h := a.history
    match f with
    | .posted d => h.balances.distribute h.available a.reading = .ok d
    | .unavailable => ¬ ∃ d, lawful h a.reading d
    | .paid c s => ∃ d, lawful h a.reading d ∧ d.toCreditor = c ∧ d.toSurety = s
  satisfies o _ f := match f with
    | .posted d => o = some d
    | .unavailable => o = none
    | .paid c s => ∃ d, o = some d ∧ d.toCreditor = c ∧ d.toSurety = s
  gap _ _ := False

theorem proceeds_realizable : JointlyRealizable proceedsModel := by
  intro a _
  let h := a.history
  let p := a.reading
  cases run : h.balances.distribute h.available p with
  | error err =>
    have absent : ¬ ∃ d, lawful h p d := by
      intro ⟨d,hd⟩
      have impossible := (distribution_iff _ _ _).mpr hd
      rw [run] at impossible; contradiction
    refine ⟨none,absent,?_⟩
    intro _ _ f proof
    cases f with
    | posted d => exact (absent ⟨d,(distribution_iff _ _ _).mp proof⟩).elim
    | unavailable => rfl
    | paid _ _ => obtain ⟨d,hd,_⟩ := proof; exact (absent ⟨d,hd⟩).elim
  | ok d =>
    have valid := (distribution_iff _ _ _).mp run
    refine ⟨some d,valid,?_⟩
    intro _ _ f proof
    cases f with
    | posted v => exact congrArg some (Except.ok.inj (run.symm.trans proof))
    | unavailable => exact (proof ⟨d,valid⟩).elim
    | paid c s =>
      obtain ⟨v,hv,cs⟩ := proof
      have same := Except.ok.inj (run.symm.trans ((distribution_iff _ _ _).mpr hv))
      exact ⟨v,congrArg some same,cs⟩

theorem proceeds_compatible : Compatible proceedsModel := joint_implies_compatible _ proceeds_realizable

/-- Расчётная реконструкция повторного платежа. Оба остатка оценены
на день второго платежа, по одному и тому же поручительству. -/
structure RepeatHistory where
  cash : Nat
  beforeDebtor : Nat
  afterDebtor : Nat

private def reconciles (h : RepeatHistory) (s : PaymentSplit) : Prop :=
  s.creditedFromSurety + s.excess = h.cash ∧
  s.creditedFromSurety = min h.cash h.afterDebtor ∧
  s.creditedFromSurety + s.repeated = min h.cash h.beforeDebtor

theorem repeat_iff (h : RepeatHistory) (ordered : h.afterDebtor ≤ h.beforeDebtor)
    (s : PaymentSplit) :
    reconciles h s ↔ s = splitPayment h.cash h.beforeDebtor h.afterDebtor := by
  cases s with
  | mk credited excess repeated =>
    simp [reconciles, splitPayment]
    omega

inductive RepeatFinding where
  | allocation (s : PaymentSplit)
  | repeated (amount : Nat)
  | otherExcess (amount : Nat)

def repeatModel : Model RepeatHistory Unit Unit Unit RepeatFinding PaymentSplit where
  admissible a := a.history.afterDebtor ≤ a.history.beforeDebtor
  possible a := reconciles a.history
  derives a _ _ f := let h := a.history
    match f with
    | .allocation s => s = splitPayment h.cash h.beforeDebtor h.afterDebtor
    | .repeated n => n + min h.cash h.afterDebtor = min h.cash h.beforeDebtor
    | .otherExcess n => n + min h.cash h.beforeDebtor = h.cash
  satisfies s _ f := match f with
    | .allocation v => v = s
    | .repeated n => n = s.repeated
    | .otherExcess n => n + s.repeated = s.excess
  gap _ _ := False

theorem repeat_realizable : JointlyRealizable repeatModel := by
  intro a ordered
  change a.history.afterDebtor ≤ a.history.beforeDebtor at ordered
  refine ⟨_, (repeat_iff a.history ordered _).mpr rfl, ?_⟩
  intro _ _ f rule
  cases f <;> simp_all [repeatModel, splitPayment] <;> omega

theorem repeat_compatible : Compatible repeatModel := joint_implies_compatible _ repeat_realizable

structure FilingBounds where
  collectible : Nat
  lower : Nat
  upper : Nat
  concurrent : Nat

private def withinBounds (h : FilingBounds) (n : Nat) : Prop :=
  min h.collectible h.lower ≤ n ∧ n ≤ min h.collectible (h.upper + h.concurrent)

private def filingResult (h : FilingBounds) :=
  resolveFiledPrincipal h.collectible h.lower h.upper h.concurrent

/-- Успешный расчёт тогда и только тогда, когда доказанные границы
определяют единственную сумму. -/
theorem filing_unique (h : FilingBounds) (n : Nat) :
    filingResult h = .ok n ↔ withinBounds h n ∧ ∀ k, withinBounds h k → k = n := by
  let lo := min h.collectible h.lower
  let hi := min h.collectible (h.upper + h.concurrent)
  change _ ↔ (lo ≤ n ∧ n ≤ hi) ∧ ∀ k, (lo ≤ k ∧ k ≤ hi) → k = n
  by_cases eq : lo = hi
  · have run : filingResult h = .ok lo := if_pos eq
    rw [run, Except.ok.injEq]
    constructor
    · intro same
      exact ⟨by omega, fun k hk => by omega⟩
    · intro ⟨bounds,_⟩
      omega
  · have fail : filingResult h ≠ .ok n := by
      unfold filingResult resolveFiledPrincipal
      rw [if_neg eq]
      split <;> intro impossible <;> contradiction
    constructor
    · intro ok; exact (fail ok).elim
    · intro ⟨bound,unique⟩
      have l := unique lo (by omega)
      have r := unique hi (by omega)
      omega

inductive FilingFinding where
  | exactAmount (n : Nat)
  | atLeast (n : Nat)
  | atMost (n : Nat)
  | unresolved

def filingModel : Model FilingBounds Unit Unit Unit FilingFinding Nat where
  admissible a := a.history.lower ≤ a.history.upper
  possible a := withinBounds a.history
  derives a _ _ f := let h := a.history
    match f with
    | .exactAmount n => filingResult h = .ok n
    | .atLeast n => n ≤ min h.collectible h.lower
    | .atMost n => min h.collectible (h.upper + h.concurrent) ≤ n
    | .unresolved => ∃ err, filingResult h = .error err
  satisfies o _ f := match f with
    | .exactAmount n => o = n
    | .atLeast n => n ≤ o
    | .atMost n => o ≤ n
    | .unresolved => True
  gap a _ := ∃ x y, withinBounds a.history x ∧ withinBounds a.history y ∧ x ≠ y

theorem filing_gap (h : FilingBounds) (ordered : h.lower ≤ h.upper) :
    (∃ err, filingResult h = .error err) ↔
      ∃ x y, withinBounds h x ∧ withinBounds h y ∧ x ≠ y := by
  let lo := min h.collectible h.lower
  let hi := min h.collectible (h.upper + h.concurrent)
  have interval : lo ≤ hi := by dsimp [lo,hi]; omega
  constructor
  · intro ⟨err,run⟩
    refine ⟨lo,hi,⟨Nat.le_refl _,interval⟩,⟨interval,Nat.le_refl _⟩,?_⟩
    intro eq
    have ok : filingResult h = .ok lo := if_pos eq
    rw [ok] at run
    contradiction
  · intro ⟨x,y,hx,hy,differ⟩
    cases run : filingResult h with
    | error err => exact ⟨err,rfl⟩
    | ok n =>
      have unique := ((filing_unique _ _).mp run).2
      exact (differ ((unique x hx).trans (unique y hy).symm)).elim

private theorem filing_witness (a : Assessment FilingBounds Unit) (n : Nat)
    (valid : withinBounds a.history n) : Composition.Witness filingModel a n := by
  refine ⟨valid,?_⟩
  intro _ _ f rule
  cases f with
  | exactAmount k => exact ((filing_unique _ _).mp rule).2 _ valid
  | atLeast k => exact Nat.le_trans rule valid.1
  | atMost k => exact Nat.le_trans valid.2 rule
  | unresolved => trivial

theorem filing_realizable : JointlyRealizable filingModel := by
  intro a ordered
  change a.history.lower ≤ a.history.upper at ordered
  apply Exists.intro (min a.history.collectible a.history.lower)
  apply filing_witness
  dsimp [withinBounds]
  omega

/-- Несколько оценок одной и той же предъявленной суммы. Общий предел задан
для этой суммы. Совместимость любых двух оценок достаточна для совместимости
всех точных выводов и границ, в том числе при пробеле в отдельной оценке. -/
theorem filing_shared_amount {I : Type} (evidence : I → Assessment FilingBounds Unit) (cap : Nat)
    (pairs : ∀ i j, ∃ n, n ≤ cap ∧ filingModel.possible (evidence i) n ∧
      filingModel.possible (evidence j) n) :
    ∃ n, n ≤ cap ∧ ∀ i, Composition.Witness filingModel (evidence i) n := by
  obtain ⟨n,limit,all⟩ := shared_nat_of_pairs (fun i => withinBounds (evidence i).history)
    cap (fun i l m u lm mu left right => ⟨Nat.le_trans left.1 lm,Nat.le_trans mu right.2⟩) pairs
  exact ⟨n,limit,fun i => filing_witness _ n (all i)⟩

theorem filing_compatible : Compatible filingModel := joint_implies_compatible _ filing_realizable

end Obligations.Audit.SuretyConsistency
