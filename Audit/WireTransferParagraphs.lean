import Audit.DesignatedTransferParagraphs
import Audit.ParagraphFields

namespace Obligations.Audit.WireTransferParagraphs
open Consistency PaymentAllocation PaymentComponents WireConsistency
open DesignatedPayment BankPayment

variable {s : Sales K P I} [DecidableEq K] [DecidableEq B]

/-- Номер выбранной продажи определяет первый долг в ведомости. Моменты
банковской истории заданы по дням, срез относится к концу дня. -/
def paymentCase (a : Assessment (History s B L) Reading) (fee day : Nat) :
    Assessment DesignatedTransferParagraphs.History Unit :=
  let h := a.history
  ⟨{debt := h.opening.debt h.side,transfer := ⟨h.amount,fee⟩,
    order := (h.opening.charges h.side).priority,received := ⟨day,0⟩,
    otherDebt := (h.opening.debt (other h.side)).total},a.cut,a.knownThrough,()⟩

def bankResult (a : Assessment (History s B L) Reading) : Outcome L :=
  let d := legalDay a.history.wire a.reading
  ⟨a.history.wire.creditorOffice,d,d.map (balances a.history a.cut.day)⟩

theorem bank_result_exact (a : Assessment (History s B L) Reading)
    (clock : a.knownThrough.before a.cut = false) (x : Outcome L) :
    Composition.Witness bank a x ↔ x = bankResult a := by
  have source : Paragraphs.Specializes (bank (s := s) (B := B) (L := L))
      (Paragraphs.entry ⟨.performance,9⟩).statement := by
    repeat first | exact .direct | apply Paragraphs.Specializes.typeArg | apply Paragraphs.Specializes.arg
  have unique (y : Outcome L) (w : Composition.Witness bank a y) : y = bankResult a := by
    obtain ⟨place,day,debts⟩ := w.1
    cases y
    simp_all [bankResult]
  constructor
  · exact unique x
  · rintro rfl
    obtain ⟨y,w⟩ := source.realizable (Paragraphs.entry ⟨.performance,9⟩).proved a clock
    exact unique y w ▸ w

inductive Posting where
  | sourceGap
  | outstanding (selected otherDebt : Debt)
  | posted (day : Nat) (entry : DesignatedTransferParagraphs.Outcome)

def posting (a : Assessment (History s B L) Reading) (fee : Nat) : Posting :=
  let h := a.history
  let opening := Posting.outstanding (h.opening.debt h.side) (h.opening.debt (other h.side))
  match legalDay h.wire a.reading with
  | none => .sourceGap
  | some none => opening
  | some (some day) => if day ≤ a.cut.day then .posted day (DesignatedTransferParagraphs.statement (paymentCase a fee day).history)
                       else opening

theorem posted_joint (a : Assessment (History s B L) Reading) (fee day : Nat)
    (clock : a.knownThrough.before a.cut = false)
    (date : legalDay a.history.wire a.reading = some (some day)) (visible : day ≤ a.cut.day) :
    let b := bankResult a
    let pay := paymentCase a fee day
    let entry := DesignatedTransferParagraphs.statement pay.history
    Composition.Witness bank a b ∧ posting a fee = .posted day entry ∧
      Composition.Witness DesignatedTransferParagraphs.model pay entry ∧
      b.debts = some (entry.transfer.result.remaining,a.history.opening.debt (other a.history.side)) ∧
      (∀ i, DesignatedTransferParagraphs.review pay.history entry (DesignatedTransferParagraphs.paragraph i) = some true) := by
  have valid : DesignatedTransferParagraphs.valid (paymentCase a fee day) := by
    refine ⟨clock,?_⟩
    change a.cut.before ⟨day,0⟩ = false
    simp [Surety.Moment.before,Nat.not_lt_of_ge visible]
  have w := (DesignatedTransferParagraphs.outcome_exact _ valid _).mpr rfl
  exact ⟨(bank_result_exact a clock _).mpr rfl,by simp [posting,date,visible],w,
    by simp [bankResult,date,balances,visible,DesignatedTransferParagraphs.statement,paymentCase],
    (DesignatedTransferParagraphs.review_joint _ valid _).mpr w⟩

/-- До подтверждённого дня исполнения применимая банковская трактовка
оставляет обе задолженности на исходном уровне. -/
theorem before_posting (a : Assessment (History s B L) Reading) (fee : Nat)
    (d : Option Nat) (date : legalDay a.history.wire a.reading = some d)
    (early : ∀ day, d = some day → a.cut.day < day) :
    let h := a.history
    let x := h.opening.debt h.side
    let y := h.opening.debt (other h.side)
    posting a fee = .outstanding x y ∧ (bankResult a).debts = some (x,y) := by
  cases d with
  | none => simp [posting,bankResult,date,balances]
  | some day => simp [posting,bankResult,date,balances,Nat.not_le_of_lt (early day rfl)]

theorem gap_iff (a : Assessment (History s B L) Reading) (fee : Nat) :
    posting a fee = .sourceGap ↔ (bank (s := s)).gap a .date := by
  change _ ↔ legalDay a.history.wire a.reading = none
  cases d : legalDay a.history.wire a.reading with
  | none => simp [posting,d]
  | some date =>
    cases date with
    | none => simp [posting,d]
    | some day => by_cases visible : day ≤ a.cut.day <;> simp [posting,d,visible]

/-- Фактическая банковская проводка и расчёт по параграфам сверены по
одним реквизитам. Проверяются компоненты долга и остаток второго договора. -/
theorem posted_ledger (a : Assessment (History s B L) Reading) (fee day : Nat)
    (date : legalDay a.history.wire a.reading = some (some day)) (visible : day ≤ a.cut.day) :
    let h := a.history
    let entry := DesignatedTransferParagraphs.statement (paymentCase a fee day).history
    ((h.wire.accountsAsOf h.opening (s.contract h.side).id h.amount a.cut.day).map
      (fun book => (book.debt h.side,book.debt (other h.side)))) =
       .ok (entry.transfer.result.remaining,h.opening.debt (other h.side)) := by
  have actual : a.history.wire.performanceDay = some day := by
    cases reading : a.reading with
    | plenum54 => simpa [legalDay,reading] using date
    | sarbash =>
      by_cases same : a.history.wire.payerBank = a.history.wire.creditorBank <;>
        simp_all [legalDay,Wire.performanceDay]
  dsimp only
  rw [ledger a.history a.cut.day,actual]
  simp [balances,visible,DesignatedTransferParagraphs.statement,paymentCase]

private instance [DecidableEq L] (b c : Outcome L) : Decidable (b = c) := by
  cases b; cases c; simp only [Outcome.mk.injEq]; infer_instance

/-- Проверка ведомости, предложенной как уже проведённая. День для проверки
четырёх расчётных параграфов берётся из трактовки банковской истории. -/
def postedReview [DecidableEq L] (a : Assessment (History s B L) Reading) (fee : Nat)
    (b : Outcome L) (o : DesignatedTransferParagraphs.Outcome) (p : Paragraphs.Paragraph) :
    Option Bool :=
  match p with
  | ⟨.performance,⟨9,_⟩⟩ => some (decide (b = bankResult a))
  | _ => do
    let d ← legalDay a.history.wire a.reading
    let day ← d
    if day ≤ a.cut.day then DesignatedTransferParagraphs.review (paymentCase a fee day).history o p
    else none

theorem posted_review_exact [DecidableEq L] (a : Assessment (History s B L) Reading)
    (fee day : Nat) (clock : a.knownThrough.before a.cut = false)
    (date : legalDay a.history.wire a.reading = some (some day)) (visible : day ≤ a.cut.day)
    (b : Outcome L) (o : DesignatedTransferParagraphs.Outcome) :
    let check := postedReview a fee b o
    let pay := paymentCase a fee day
    (check ⟨.performance,9⟩ = some true ∧
      ∀ i, check (DesignatedTransferParagraphs.paragraph i) = some true) ↔
      b = bankResult a ∧ o = DesignatedTransferParagraphs.statement pay.history := by
  dsimp only
  have valid : DesignatedTransferParagraphs.valid (paymentCase a fee day) :=
    ⟨clock,by change a.cut.before ⟨day,0⟩ = false; simp [Surety.Moment.before,Nat.not_lt_of_ge visible]⟩
  have atTopic (i : DesignatedTransferParagraphs.Topic) :
      postedReview a fee b o (DesignatedTransferParagraphs.paragraph i) =
      DesignatedTransferParagraphs.review (paymentCase a fee day).history o
        (DesignatedTransferParagraphs.paragraph i) := by
    cases i <;> simp [postedReview,DesignatedTransferParagraphs.paragraph,date,visible,bind,Option.bind]
  simp only [atTopic,DesignatedTransferParagraphs.review_joint _ valid,
    DesignatedTransferParagraphs.outcome_exact _ valid]
  change ((some (decide (b = bankResult a)) = some true) ∧ _) ↔ _
  simp

/-- Выписка по процентам составлена на день исполнения до отражения этой
квитанции. Ключ обязанности, эпизод и валюта предоставлены для продажи.
Сверяется непогашенное требование с учётом уже учтённых выплат. -/
def verifyInterest [DecidableEq P] (a : Assessment (History s B L) Reading)
    (h : DefaultInterestConsistency.History K P) (duty episode currency : K) (day : Nat) :
    Except (Damages.DefaultInterest.Issue K) Nat :=
  let ref := h.account.ref
  if ref.contract != (s.contract a.history.side).id || ref.duty != duty || ref.episode != episode ||
      ref.debtor != s.buyer || ref.creditor != s.seller || h.account.currency != currency then .error .scope
  else do
    let claim ← h.account.claims h.file ⟨day,0⟩ a.knownThrough
    let due ← claim.interest
    if due = (a.history.opening.debt a.history.side).delayInterest then return due else throw .scope

theorem interest_and_posting [DecidableEq P] (a : Assessment (History s B L) Reading)
    (h : DefaultInterestConsistency.History K P) (duty episode currency : K) (fee day : Nat)
    (clock : a.knownThrough.before a.cut = false)
    (date : legalDay a.history.wire a.reading = some (some day)) (visible : day ≤ a.cut.day)
    (valid : (DefaultInterestConsistency.model K P).admissible ⟨h,⟨day,0⟩,a.knownThrough,()⟩)
    (checked : verifyInterest a h duty episode currency day = .ok due) :
    let pay := paymentCase a fee day
    let entry := DesignatedTransferParagraphs.statement pay.history
    ∃ claims, Composition.Witness (DefaultInterestConsistency.model K P)
      ⟨h,⟨day,0⟩,a.knownThrough,()⟩ claims ∧ claims.interest = .ok due ∧
      Composition.Witness bank a (bankResult a) ∧ posting a fee = .posted day entry ∧
      Composition.Witness DesignatedTransferParagraphs.model pay entry ∧
      entry.transfer.result.remaining.delayInterest =
        due - (a.history.amount - (pay.history.debt.costs + pay.history.debt.useInterest + pay.history.debt.principal)) := by
  have source : Paragraphs.Specializes (DefaultInterestConsistency.model K P)
      (Paragraphs.entry ⟨.liability,3⟩).statement := by
    repeat first | exact .direct | apply Paragraphs.Specializes.typeArg | apply Paragraphs.Specializes.arg
  obtain ⟨claims,w⟩ := source.realizable (Paragraphs.entry ⟨.liability,3⟩).proved _ valid
  have run := w.2 () () (.report _) rfl
  change h.account.claims h.file ⟨day,0⟩ a.knownThrough = .ok claims at run
  obtain ⟨n,d,interest,_⟩ := w.1.2
  simp only [verifyInterest,run,interest,bind,Except.bind,pure,Except.pure] at checked
  split at checked
  · contradiction
  · split at checked
    · rename_i same
      cases checked
      obtain ⟨bw,posted,pw,_,_⟩ := posted_joint a fee day clock date visible
      refine ⟨claims,w,interest,bw,posted,pw,?_⟩
      rw [same]
      exact (lastInLine ..).1
    · contradiction

/-- К пяти проверкам банковской ведомости добавлена сверка остатка процентов
по гл. 5 § 4. Ошибка в выписке сохраняет причину, а неопределённая дата
исполнения оставляет открытым вопрос об остатке после платежа. -/
def reviewWithInterest [DecidableEq P] [DecidableEq L] (a : Assessment (History s B L) Reading)
    (h : DefaultInterestConsistency.History K P) (duty episode currency : K)
    (fee : Nat) (b : Outcome L) (o : DesignatedTransferParagraphs.Outcome) (p : Paragraphs.Paragraph) :
    Except (Damages.DefaultInterest.Issue K) (Option Bool) :=
  match p with
  | ⟨.liability,⟨3,_⟩⟩ => do
    let some (some day) := legalDay a.history.wire a.reading | return none
    if a.cut.day < day then return none
    let due ← verifyInterest a h duty episode currency day
    let debt := a.history.opening.debt a.history.side
    return some (o.transfer.result.remaining.delayInterest ==
      due - (a.history.amount - (debt.costs + debt.useInterest + debt.principal)))
  | _ => .ok (postedReview a fee b o p)

theorem six_checks_exact [DecidableEq P] [DecidableEq L] (a : Assessment (History s B L) Reading)
    (h : DefaultInterestConsistency.History K P) (duty episode currency : K) (fee day : Nat)
    (clock : a.knownThrough.before a.cut = false)
    (date : legalDay a.history.wire a.reading = some (some day)) (visible : day ≤ a.cut.day)
    (valid : (DefaultInterestConsistency.model K P).admissible ⟨h,⟨day,0⟩,a.knownThrough,()⟩)
    (checked : verifyInterest a h duty episode currency day = .ok due)
    (b : Outcome L) (o : DesignatedTransferParagraphs.Outcome) :
    let check := reviewWithInterest a h duty episode currency fee b o
    let pay := paymentCase a fee day
    (check ⟨.liability,3⟩ = .ok (some true) ∧ check ⟨.performance,9⟩ = .ok (some true) ∧
       ∀ i, check (DesignatedTransferParagraphs.paragraph i) = .ok (some true)) ↔
      b = bankResult a ∧ o = DesignatedTransferParagraphs.statement pay.history := by
  dsimp only
  have topic (i : DesignatedTransferParagraphs.Topic) :
      reviewWithInterest a h duty episode currency fee b o (DesignatedTransferParagraphs.paragraph i) =
      .ok (postedReview a fee b o (DesignatedTransferParagraphs.paragraph i)) := by cases i <;> rfl
  have bankTopic : reviewWithInterest a h duty episode currency fee b o ⟨.performance,9⟩ =
      .ok (postedReview a fee b o ⟨.performance,9⟩) := rfl
  simp only [topic,bankTopic,Except.ok.injEq]
  have five := posted_review_exact a fee day clock date visible b o
  dsimp only at five
  rw [five]
  constructor
  · exact And.right
  · rintro ⟨rfl,rfl⟩
    obtain ⟨_,_,_,_,_,_,balance⟩ := interest_and_posting a h duty episode currency fee day clock date visible valid checked
    refine ⟨?_,rfl,rfl⟩
    simp [reviewWithInterest,date,Nat.not_lt_of_ge visible,checked,bind,Except.bind,pure,Except.pure,
      paymentCase]
    exact balance

structure UseTerms where
  startDay : Nat
  regime : InterestForUse.Regime
  calendar : Nat → InterestForUse.Day
  capitalization : InterestForUse.Capitalization := .noClause
  rounding : CurrencyClause.Rounding := .exact

def useHistory (a : Assessment (History s B L) Reading) (terms : UseTerms) :
    UseInterestConsistency.History s :=
  ⟨⟨a.history.side,a.history.opening,terms.startDay⟩,terms.regime,terms.calendar,
   terms.capitalization,terms.rounding,a.history.amount⟩

def afterPeriod (a : Assessment (History s B L) Reading) (c : InterestForUse.Account s) :=
  {a with history := {a.history with side := c.side,opening := c.accounts}}

def closeForWire (a : Assessment (History s B L) Reading) (terms : UseTerms) :
    Except InterestForUse.Issue (Option (InterestForUse.Account s)) :=
  match legalDay a.history.wire a.reading with
  | some (some day) => if day ≤ a.cut.day then (UseInterestConsistency.close (useHistory a terms) day).map some
                       else .ok none
  | _ => .ok none

private theorem use_balance (a : Assessment (History s B L) Reading) (terms : UseTerms) (fee day : Nat)
    (closed : UseInterestConsistency.close (useHistory a terms) day = .ok c) :
    let pay := paymentCase (afterPeriod a c) fee day
    let entry := DesignatedTransferParagraphs.statement pay.history
    let x := UseInterestConsistency.Balances.mk pay.history.debt entry.transfer.result.remaining
      (c.accounts.debt (other c.side)) entry.transfer.result.unapplied
    UseInterestConsistency.calculated (useHistory a terms) day = .ok x := by
  let h := useHistory a terms
  have eq := UseInterestConsistency.closing h day
  change UseInterestConsistency.close h day = .ok c at closed
  rw [closed] at eq
  cases run : UseInterestConsistency.accrued h day with
  | error err => simp [run,Except.map] at eq
  | ok interest =>
    simp [run,Except.map] at eq
    obtain ⟨_,_,debt,otherDebt,priority⟩ := eq
    change UseInterestConsistency.calculated h day = _
    simp [UseInterestConsistency.calculated,run,Except.map,afterPeriod,paymentCase,
      DesignatedTransferParagraphs.statement,debt,otherDebt,priority]
    exact ⟨rfl,rfl⟩

theorem interest_period_joint [DecidableEq P] (a : Assessment (History s B L) Reading)
    (terms : UseTerms) (h : DefaultInterestConsistency.History K P) (duty episode currency : K)
    (fee day : Nat) (clock : a.knownThrough.before a.cut = false)
    (date : legalDay a.history.wire a.reading = some (some day)) (visible : day ≤ a.cut.day)
    (closed : closeForWire a terms = .ok (some c))
    (valid : (DefaultInterestConsistency.model K P).admissible ⟨h,⟨day,0⟩,a.knownThrough,()⟩)
    (checked : verifyInterest (afterPeriod a c) h duty episode currency day = .ok due) :
    let next := afterPeriod a c
    let pay := paymentCase next fee day
    let entry := DesignatedTransferParagraphs.statement pay.history
    let balances := UseInterestConsistency.Balances.mk pay.history.debt entry.transfer.result.remaining
      (c.accounts.debt (other c.side)) entry.transfer.result.unapplied
    Composition.Witness UseInterestConsistency.period ⟨useHistory a terms,⟨day,0⟩,a.knownThrough,()⟩ (.ok balances) ∧
      ∃ claims, Composition.Witness (DefaultInterestConsistency.model K P)
        ⟨h,⟨day,0⟩,a.knownThrough,()⟩ claims ∧ claims.interest = .ok due ∧
        Composition.Witness bank next (bankResult next) ∧ posting next fee = .posted day entry ∧
        Composition.Witness DesignatedTransferParagraphs.model pay entry := by
  have periodClosed : UseInterestConsistency.close (useHistory a terms) day = .ok c := by
    simp [closeForWire,date,visible] at closed
    cases r : UseInterestConsistency.close (useHistory a terms) day <;> simp_all [Except.map]
  have source : Paragraphs.Specializes (UseInterestConsistency.period (s := s)) (Paragraphs.entry ⟨.performance,11⟩).statement := by
    repeat first | exact .direct | apply Paragraphs.Specializes.typeArg | apply Paragraphs.Specializes.arg
  have periodClock : a.knownThrough.before ⟨day,0⟩ = false := by
    simp [Surety.Moment.before] at clock ⊢
    omega
  obtain ⟨x,w⟩ := source.realizable (Paragraphs.entry ⟨.performance,11⟩).proved
    ⟨useHistory a terms,⟨day,0⟩,a.knownThrough,()⟩ periodClock
  have eq := w.1.1.trans (use_balance a terms fee day periodClosed)
  obtain ⟨claims,iw,amount,bw,post,pw,_⟩ := interest_and_posting (afterPeriod a c) h duty episode currency
    fee day clock date visible valid checked
  exact ⟨eq ▸ w,claims,iw,amount,bw,post,pw⟩

/-- Проверка с двумя выписками. Ошибки начисления сохраняют вид требования. -/
inductive PeriodIssue (K : Type) where
  | use (why : InterestForUse.Issue)
  | delay (why : Damages.DefaultInterest.Issue K)
  deriving DecidableEq

private def reviewClosed [DecidableEq P] [DecidableEq L] (a : Assessment (History s B L) Reading)
    (terms : UseTerms) (h : DefaultInterestConsistency.History K P) (duty episode currency : K)
    (fee : Nat) (b : Outcome L) (o : DesignatedTransferParagraphs.Outcome) (p : Paragraphs.Paragraph) :
    Except (PeriodIssue K) (Option Bool) := do
  let some c ← (closeForWire a terms).mapError PeriodIssue.use | return none
  let next := afterPeriod a c
  match p with
  | ⟨.performance,⟨11,_⟩⟩ =>
    let balances ← (UseInterestConsistency.calculated (useHistory a terms) c.throughDay).mapError PeriodIssue.use
    return some (decide (balances.remaining = o.transfer.result.remaining ∧
      balances.excess = o.transfer.result.unapplied ∧ balances.otherDebt.total = o.accounts (.debt .second)))
  | _ => (reviewWithInterest next h duty episode currency fee b o p).mapError PeriodIssue.delay

/-- Размер дополнительного начисления, который предполагает ведомость.
Суммы относятся к назначенному договору; избыток остаётся незачтённым. -/
def impliedInterest (opening paid balance excess : Nat) := balance + paid - excess - opening

def balancesFit (opening otherDebt paid balance otherBalance excess : Nat) : Bool :=
  let accrued := impliedInterest opening paid balance excess
  decide (balance = opening + accrued - paid ∧ otherBalance = otherDebt ∧
    excess = paid - (opening + accrued))

theorem implied_interest_unique (opening paid balance excess accrued : Nat)
    (closing : balance = opening + accrued - paid) (unused : excess = paid - (opening + accrued)) :
    impliedInterest opening paid balance excess = accrued := by
  unfold impliedInterest
  omega

theorem balances_fit_exact (opening otherDebt paid balance otherBalance excess : Nat) :
    balancesFit opening otherDebt paid balance otherBalance excess = true ↔
      ∃ accrued, balance = opening + accrued - paid ∧ otherBalance = otherDebt ∧
        excess = paid - (opening + accrued) := by
  simp only [balancesFit,decide_eq_true_eq]
  constructor
  · intro h; exact ⟨_,h⟩
  · rintro ⟨n,h1,h2,h3⟩
    have eq := implied_interest_unique opening paid balance excess n h1 h3
    exact eq.symm ▸ And.intro h1 (And.intro h2 h3)

def dischargeFits (a : Assessment (History s B L) Reading) (o : DesignatedTransferParagraphs.Outcome) :=
  let h := a.history
  balancesFit (h.opening.debt h.side).total (h.opening.debt (other h.side)).total h.amount
    (o.accounts (.debt .first)) (o.accounts (.debt .second)) (o.accounts .unapplied)

theorem closed_discharge_fits (a : Assessment (History s B L) Reading) (terms : UseTerms)
    (fee day : Nat) (closed : UseInterestConsistency.close (useHistory a terms) day = .ok c) :
    dischargeFits a (DesignatedTransferParagraphs.statement (paymentCase (afterPeriod a c) fee day).history) = true := by
  let h := useHistory a terms
  have eq := UseInterestConsistency.closing h day
  change UseInterestConsistency.close h day = .ok c at closed
  rw [closed] at eq
  cases run : UseInterestConsistency.accrued h day with
  | error err => simp [run,Except.map] at eq
  | ok n =>
    simp [run,Except.map] at eq
    obtain ⟨_,_,debt,otherDebt,_⟩ := eq
    apply (balances_fit_exact ..).mpr
    refine ⟨n,?_⟩
    simp [DesignatedTransferParagraphs.statement,paymentCase,afterPeriod,debt,otherDebt,
      UseInterestConsistency.addInterest,Debt.total,h,useHistory]
    omega

/-- Отрицательная проверка исключает ведомость при любом восполнении
календаря ставок, даже если исходный календарь не позволяет закрыть период. -/
theorem incompatible_discharge (a : Assessment (History s B L) Reading)
    (o : DesignatedTransferParagraphs.Outcome) (bad : dischargeFits a o = false)
    (terms : UseTerms) (fee day : Nat) (closed : UseInterestConsistency.close (useHistory a terms) day = .ok c) :
    o.accounts ≠ (DesignatedTransferParagraphs.statement (paymentCase (afterPeriod a c) fee day).history).accounts := by
  intro same
  have good := closed_discharge_fits a terms fee day closed
  unfold dischargeFits at bad good
  rw [same,good] at bad
  contradiction

/-- Восстановление всей ведомости при заданной дополнительной плате
за пользование, с прежней очередностью, комиссией и назначением. -/
def statementForAmount (a : Assessment (History s B L) Reading) (fee day accrued : Nat) :=
  let pay := (paymentCase a fee day).history
  DesignatedTransferParagraphs.statement {pay with debt := UseInterestConsistency.addInterest pay.debt accrued}

def inferredAmount (a : Assessment (History s B L) Reading) (o : DesignatedTransferParagraphs.Outcome) :=
  impliedInterest (a.history.opening.debt a.history.side).total a.history.amount
    (o.accounts (.debt .first)) (o.accounts .unapplied)

theorem infer_statement (a : Assessment (History s B L) Reading) (fee day accrued : Nat) :
    inferredAmount a (statementForAmount a fee day accrued) = accrued := by
  apply implied_interest_unique
  all_goals simp [statementForAmount,DesignatedTransferParagraphs.statement,paymentCase,
    UseInterestConsistency.addInterest,Debt.total] <;> omega

/-- Возвращается единственная арифметически допустимая сумма начисления,
если при ней совпадают все поля предложенной ведомости. -/
def reconcileStatement (a : Assessment (History s B L) Reading) (fee day : Nat)
    (o : DesignatedTransferParagraphs.Outcome) : Option Nat :=
  let n := inferredAmount a o
  if o = statementForAmount a fee day n then some n else none

theorem reconcile_exact (a : Assessment (History s B L) Reading) (fee day n : Nat)
    (o : DesignatedTransferParagraphs.Outcome) :
    reconcileStatement a fee day o = some n ↔ o = statementForAmount a fee day n := by
  constructor
  · intro read
    simp only [reconcileStatement] at read
    split at read
    · cases read; assumption
    · contradiction
  · rintro rfl
    simp [reconcileStatement,infer_statement]

theorem closed_statement (a : Assessment (History s B L) Reading) (terms : UseTerms)
    (fee day : Nat) (closed : UseInterestConsistency.close (useHistory a terms) day = .ok c) :
    ∃ n, UseInterestConsistency.accrued (useHistory a terms) day = .ok n ∧
      DesignatedTransferParagraphs.statement (paymentCase (afterPeriod a c) fee day).history =
        statementForAmount a fee day n := by
  have eq := UseInterestConsistency.closing (useHistory a terms) day
  rw [closed] at eq
  cases run : UseInterestConsistency.accrued (useHistory a terms) day with
  | error err => simp [run,Except.map] at eq
  | ok n =>
    simp [run,Except.map] at eq
    obtain ⟨_,_,debt,otherDebt,priority⟩ := eq
    refine ⟨n,rfl,?_⟩
    simp [statementForAmount,paymentCase,afterPeriod] at *
    simp [DesignatedTransferParagraphs.statement,debt,otherDebt,priority,useHistory]

/-- Оценивается целая ведомость проведённого перевода. При недостающей ставке
арифметическая несовместимость даёт отказ, а допустимое начисление требует
подтверждения. Остальные причины отсутствия расчёта передаются без изменений. -/
def checkStatement (a : Assessment (History s B L) Reading) (terms : UseTerms)
    (fee : Nat) (o : DesignatedTransferParagraphs.Outcome) : Except InterestForUse.Issue (Option Bool) :=
  match legalDay a.history.wire a.reading with
  | some (some day) =>
    if a.cut.day < day then .ok none else
    match UseInterestConsistency.close (useHistory a terms) day with
    | .ok c => .ok (some (decide (o = DesignatedTransferParagraphs.statement (paymentCase (afterPeriod a c) fee day).history)))
    | .error .rateMissing => if (reconcileStatement a fee day o).isNone then .ok (some false) else .error .rateMissing
    | .error e => .error e
  | _ => .ok none

theorem missing_rate_rejection (a : Assessment (History s B L) Reading) (terms : UseTerms)
    (fee day : Nat) (o : DesignatedTransferParagraphs.Outcome)
    (date : legalDay a.history.wire a.reading = some (some day)) (visible : day ≤ a.cut.day)
    (missing : UseInterestConsistency.close (useHistory a terms) day = .error .rateMissing) :
    checkStatement a terms fee o = .ok (some false) ↔
      ∀ n, o ≠ statementForAmount a fee day n := by
  simp only [checkStatement,date,Nat.not_lt_of_ge visible,if_false,missing]
  cases result : reconcileStatement a fee day o with
  | none =>
    simp only [Option.isNone,if_true,true_iff]
    intro n eq
    have ok := (reconcile_exact a fee day n o).mpr eq
    rw [result] at ok
    contradiction
  | some n =>
    have eq := (reconcile_exact a fee day n o).mp result
    simp [Option.isNone]
    exact ⟨n,eq⟩

theorem rejected_for_every_calendar (a : Assessment (History s B L) Reading) (terms alternative : UseTerms)
    (fee day : Nat) (o : DesignatedTransferParagraphs.Outcome)
    (date : legalDay a.history.wire a.reading = some (some day)) (visible : day ≤ a.cut.day)
    (missing : UseInterestConsistency.close (useHistory a terms) day = .error .rateMissing)
    (reject : checkStatement a terms fee o = .ok (some false))
    (closed : UseInterestConsistency.close (useHistory a alternative) day = .ok c) :
    o ≠ DesignatedTransferParagraphs.statement (paymentCase (afterPeriod a c) fee day).history := by
  obtain ⟨n,_,eq⟩ := closed_statement a alternative fee day closed
  rw [eq]
  exact (missing_rate_rejection a terms fee day o date visible missing).mp reject n

private def reviewedParagraph : Paragraphs.Paragraph → Bool
  | ⟨.performance,⟨2,_⟩⟩ | ⟨.performance,⟨9,_⟩⟩ | ⟨.performance,⟨11,_⟩⟩
  | ⟨.performance,⟨13,_⟩⟩ | ⟨.performance,⟨14,_⟩⟩ | ⟨.liability,⟨3,_⟩⟩
  | ⟨.termination,⟨1,_⟩⟩ => true
  | _ => false

/-- Место и дата банковского исполнения определяются до расчёта сумм.
Внешнее none в дате означает пробел трактовки, внутреннее — отсутствие события. -/
def bankFacts (a : Assessment (History s B L) Reading) :=
  (a.history.wire.creditorOffice,legalDay a.history.wire a.reading)

def periodReview [DecidableEq P] [DecidableEq L] (a : Assessment (History s B L) Reading)
    (terms : UseTerms) (h : DefaultInterestConsistency.History K P) (duty episode currency : K)
    (fee : Nat) (b : Outcome L) (o : DesignatedTransferParagraphs.Outcome) (p : Paragraphs.Paragraph) :
    Except (PeriodIssue K) (Option Bool) :=
  if !reviewedParagraph p then .ok none else
    match p with
    | ⟨.performance,⟨9,_⟩⟩ =>
      if (b.place,b.day) ≠ bankFacts a then .ok (some false)
      else if b.day.isNone then .ok (some b.debts.isNone)
      else reviewClosed a terms h duty episode currency fee b o p
    | ⟨.termination,⟨1,_⟩⟩ =>
      match reviewClosed a terms h duty episode currency fee b o p with
      | .error (.use .rateMissing) => if dischargeFits a o then .error (.use .rateMissing) else .ok (some false)
      | result => result
    | _ => reviewClosed a terms h duty episode currency fee b o p

theorem bank_facts_forced (a : Assessment (History s B L) Reading) (b : Outcome L)
    (w : Composition.Witness bank a b) : (b.place,b.day) = bankFacts a := by
  obtain ⟨place,day,_⟩ := w.1
  exact Prod.ext place day

theorem wrong_bank_facts [DecidableEq P] [DecidableEq L] (a : Assessment (History s B L) Reading)
    (terms : UseTerms) (h : DefaultInterestConsistency.History K P) (duty episode currency : K)
    (fee : Nat) (b : Outcome L) (o : DesignatedTransferParagraphs.Outcome)
    (wrong : (b.place,b.day) ≠ bankFacts a) :
    periodReview a terms h duty episode currency fee b o ⟨.performance,9⟩ = .ok (some false) ∧
      ¬ Composition.Witness bank a b :=
  ⟨by simp [periodReview,reviewedParagraph,wrong],fun w => wrong (bank_facts_forced a b w)⟩

/-- При пробеле в основной трактовке известное место и два открытых поля
в точности характеризуют возможный банковский отчёт. -/
theorem bank_gap_exact [DecidableEq P] [DecidableEq L] (a : Assessment (History s B L) Reading)
    (terms : UseTerms) (h : DefaultInterestConsistency.History K P) (duty episode currency : K)
    (fee : Nat) (b : Outcome L) (o : DesignatedTransferParagraphs.Outcome)
    (clock : a.knownThrough.before a.cut = false) (gap : legalDay a.history.wire a.reading = none) :
    periodReview a terms h duty episode currency fee b o ⟨.performance,9⟩ = .ok (some true) ↔
      Composition.Witness bank a b := by
  rw [bank_result_exact a clock b]
  obtain ⟨place,day,debts⟩ := b
  simp [periodReview,reviewedParagraph,bankFacts,bankResult,gap]
  split <;> simp_all [Outcome.mk.injEq]
  cases debts <;> simp_all

theorem seven_checks_exact [DecidableEq P] [DecidableEq L] (a : Assessment (History s B L) Reading)
    (terms : UseTerms) (h : DefaultInterestConsistency.History K P) (duty episode currency : K)
    (fee day : Nat) (clock : a.knownThrough.before a.cut = false)
    (date : legalDay a.history.wire a.reading = some (some day)) (visible : day ≤ a.cut.day)
    (closed : closeForWire a terms = .ok (some c))
    (valid : (DefaultInterestConsistency.model K P).admissible ⟨h,⟨day,0⟩,a.knownThrough,()⟩)
    (checked : verifyInterest (afterPeriod a c) h duty episode currency day = .ok due)
    (b : Outcome L) (o : DesignatedTransferParagraphs.Outcome) :
    let check := periodReview a terms h duty episode currency fee b o
    (check ⟨.performance,11⟩ = .ok (some true) ∧ check ⟨.liability,3⟩ = .ok (some true) ∧
     check ⟨.performance,9⟩ = .ok (some true) ∧
     ∀ i, check (DesignatedTransferParagraphs.paragraph i) = .ok (some true)) ↔
      b = bankResult (afterPeriod a c) ∧
      o = DesignatedTransferParagraphs.statement (paymentCase (afterPeriod a c) fee day).history := by
  dsimp only
  let next := afterPeriod a c
  have liftCheck (e : Except (Damages.DefaultInterest.Issue K) (Option Bool)) :
      e.mapError PeriodIssue.delay = .ok (some true) ↔ e = .ok (some true) := by cases e <;> simp [Except.mapError]
  have six := six_checks_exact next h duty episode currency fee day clock date visible valid checked b o
  dsimp only at six
  let check := periodReview a terms h duty episode currency fee b o
  let old := reviewWithInterest next h duty episode currency fee b o
  have forward (p : Paragraphs.Paragraph) (eq : check p = (old p).mapError PeriodIssue.delay) :
      check p = .ok (some true) ↔ old p = .ok (some true) := eq ▸ liftCheck _
  have f1 : check ⟨.liability,3⟩ = (old ⟨.liability,3⟩).mapError PeriodIssue.delay := by
    simp [check,periodReview,reviewedParagraph,reviewClosed,closed,bind,Except.bind,Except.mapError,next,old]
  have f2 : check ⟨.performance,9⟩ = (old ⟨.performance,9⟩).mapError PeriodIssue.delay := by
    by_cases facts : (b.place,b.day) = bankFacts a
    · have dd := congrArg Prod.snd facts
      change b.day = legalDay a.history.wire a.reading at dd
      have same : (b.place,some (some day)) = bankFacts a := by simpa only [dd,date] using facts
      simp [check,periodReview,reviewedParagraph,facts,same,dd,date,reviewClosed,closed,bind,Except.bind,
        Except.mapError,next,old]
    · have wrong : b ≠ bankResult next := by
        rintro rfl
        exact facts rfl
      simp [check,periodReview,reviewedParagraph,facts,old,reviewWithInterest,postedReview,wrong,Except.mapError]
  have f3 (i : DesignatedTransferParagraphs.Topic) : check (DesignatedTransferParagraphs.paragraph i) =
      (old (DesignatedTransferParagraphs.paragraph i)).mapError PeriodIssue.delay := by
    cases i <;> simp [check,periodReview,reviewedParagraph,reviewClosed,closed,bind,Except.bind,Except.mapError,next,old,DesignatedTransferParagraphs.paragraph]
    cases reviewWithInterest (afterPeriod a c) h duty episode currency fee b o ⟨.termination,1⟩ <;> rfl
  constructor
  · rintro ⟨_,one,two,rest⟩
    exact six.mp ⟨(forward _ f1).mp one,(forward _ f2).mp two,fun i => (forward _ (f3 i)).mp (rest i)⟩
  · intro correct
    obtain ⟨one,two,rest⟩ := six.mpr correct
    refine ⟨?_,(forward _ f1).mpr one,(forward _ f2).mpr two,fun i => (forward _ (f3 i)).mpr (rest i)⟩
    have periodClosed : UseInterestConsistency.close (useHistory a terms) day = .ok c := by
      simp [closeForWire,date,visible] at closed
      cases r : UseInterestConsistency.close (useHistory a terms) day <;> simp_all [Except.map]
    have ends := UseInterestConsistency.closing (useHistory a terms) day
    rw [periodClosed] at ends
    have dayEq : c.throughDay = day := by
      cases r : UseInterestConsistency.accrued (useHistory a terms) day <;> simp [r,Except.map] at ends
      exact ends.2.1
    rw [correct.2]
    simp [periodReview,reviewClosed,reviewedParagraph,closed,dayEq,use_balance a terms fee day periodClosed,bind,Except.bind,
      Except.mapError,pure,Except.pure,DesignatedTransferParagraphs.statement,paymentCase,afterPeriod]

/-- Общие поля двух ведомостей по назначенному и второму долгу. Пустая
банковская строка не утверждает размер долга. -/
def balanceReports (b : Outcome L) (o : DesignatedTransferParagraphs.Outcome) :
    Paragraphs.Paragraph → ParagraphFields.Report Side (fun _ => Nat)
  | ⟨.performance,⟨9,_⟩⟩ => fun side => b.debts.map fun debts =>
      match side with | .first => debts.1.total | .second => debts.2.total
  | ⟨.termination,⟨1,_⟩⟩ => fun side => some (o.accounts (.debt side))
  | _ => fun _ => none

theorem posted_reports_compatible (a : Assessment (History s B L) Reading) (fee day : Nat)
    (clock : a.knownThrough.before a.cut = false)
    (date : legalDay a.history.wire a.reading = some (some day)) (visible : day ≤ a.cut.day) :
    let entry := DesignatedTransferParagraphs.statement (paymentCase a fee day).history
    ParagraphFields.compatible (balanceReports (bankResult a) entry) := by
  let entry := DesignatedTransferParagraphs.statement (paymentCase a fee day).history
  obtain ⟨_,_,w,debts,_⟩ := posted_joint a fee day clock date visible
  have link := ((Family.witness_iff ..).mp w).1
  have first : entry.accounts (.debt .first) = entry.transfer.result.remaining.total := link.2.1
  have second : entry.accounts (.debt .second) = (a.history.opening.debt (other a.history.side)).total := link.2.2.1
  have agrees (p : Paragraphs.Paragraph) : ParagraphFields.extendsReport
      (fun side => entry.accounts (.debt side)) (balanceReports (bankResult a) entry p) := by
    intro k v h
    unfold balanceReports at h
    split at h
    · rw [debts] at h
      cases k <;> cases h <;> assumption
    · exact Option.some.inj h
    · contradiction
  exact fun p q k x y hx hy => (agrees p k x hx).symm.trans (agrees q k y hy)

private def sales : Sales Nat String Nat := ⟨"продавец","покупатель",
  ⟨1,17,120,8,.unsecured⟩,⟨2,18,90,8,.unsecured⟩,by decide⟩

private def sample (payerBank : Nat) (reading : Reading) (day : Nat) (side : Side) :
    Assessment (History sales Nat String) Reading :=
  ⟨⟨⟨sales.opening,{costs := 2000,useInterest := 3000},{}⟩,
    ⟨payerBank,2,"Пермь",some 12,some 13⟩,fun _ => "Москва",side,18000⟩,
    ⟨day,0⟩,⟨day,0⟩,reading⟩

private def summary (p : Posting) : Option (Nat × Nat × Nat × Nat) :=
  match p with
  | .sourceGap => none
  | .outstanding x y => some (x.total,y.total,0,0)
  | .posted _ o => some (o.accounts (.debt .first),o.accounts (.debt .second),
                         o.accounts .unapplied,o.transfer.debit)

#guard summary (posting (sample 1 .sarbash 11 .first) 200) == some (17000,9000,0,0)
#guard summary (posting (sample 1 .sarbash 12 .first) 200) == some (0,9000,1000,18200)
#guard summary (posting (sample 1 .sarbash 12 .second) 200) == some (0,17000,9000,18200)
#guard summary (posting (sample 2 .sarbash 13 .first) 200) == none
#guard summary (posting (sample 2 .plenum54 12 .first) 200) == some (17000,9000,0,0)
#guard summary (posting (sample 2 .plenum54 13 .first) 200) == some (0,9000,1000,18200)

/-- Входной размер процентов уже установлен. Одна банковская комиссия
взимается отдельно независимо от суммы, дошедшей до последней очереди. -/
private def accruedSample (amount : Nat) :=
  let a := sample 1 .sarbash 12 .first
  let opening := a.history.opening
  {a with history := {a.history with amount,opening := {opening with first := {opening.first with delayInterest := 3000}}}}

private def interestBalance (amount : Nat) := do
  let .posted _ o := posting (accruedSample amount) 200 | none
  return (o.transfer.result.remaining.delayInterest,o.accounts .unapplied,o.transfer.debit)

#guard interestBalance 17000 == some (3000,0,17200)
#guard interestBalance 18000 == some (2000,0,18200)
#guard interestBalance 20000 == some (0,0,20200)
#guard interestBalance 20500 == some (0,500,20700)

private def interestAccount : Damages.DefaultInterest.Account Nat String :=
  let installments : Security.Installments Nat String :=
    ⟨7,sales.buyer,sales.seller,1,12000,[⟨10,12000⟩],by decide,[]⟩
  let rates : Damages.DefaultInterest.Rates Nat :=
    {depositsFrom := 0,keyFrom := 1,ruble := 9,year := fun _ => .common,
     deposits := fun _ _ _ => none,keyRate := fun _ => some 3650}
  Damages.DefaultInterest.ofInstallments 1 8 9 10 installments 11 ⟨12,0⟩ rates (fun _ => .liable)

private def interestFile : Damages.File Nat String :=
  {ref := interestAccount.ref,market := ⟨10,9,none,none,none,none,[]⟩,completeThrough := ⟨12,0⟩,
   heads := [],receipts := [⟨interestAccount.ref,101,9,⟨11,1⟩,⟨11,1⟩,.paidInterest395,4⟩]}

private def interestHistory : DefaultInterestConsistency.History Nat String :=
  ⟨interestAccount,interestFile,((interestAccount.accrued ⟨12,0⟩ ⟨12,0⟩).toOption.getD {}),⟨0,0,0,0⟩,[],interestFile.receipts,[]⟩

private def matchedSample (balance : Nat) :=
  let a := sample 1 .sarbash 12 .first
  let opening := a.history.opening
  {a with history := {a.history with amount := 17005,opening := {opening with first := {opening.first with delayInterest := balance}}}}

example : verifyInterest (matchedSample 20) interestHistory 7 8 9 12 = .ok 20 ∧
    verifyInterest (matchedSample 24) interestHistory 7 8 9 12 = .error .scope ∧
    verifyInterest (matchedSample 20) interestHistory 7 18 9 12 = .error .scope ∧
    summary (posting (matchedSample 20) 200) = some (15,9000,0,17205) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

example : (DefaultInterestConsistency.model Nat String).admissible
    ⟨interestHistory,⟨12,0⟩,⟨12,0⟩,()⟩ := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def reviewedSample :=
  let a := sample 1 .sarbash 12 .first
  let o := DesignatedTransferParagraphs.statement (paymentCase a 200 12).history
  postedReview a 200 (bankResult a) o

#guard (ParagraphReview.paragraphs.filter (fun p => reviewedSample p == some true)).length == 5
#guard (ParagraphReview.paragraphs.filter (fun p => (reviewedSample p).isNone)).length == 100

private def reviewedInterest (openingBalance : Nat) (reportedBalance : Nat) :=
  let a := matchedSample openingBalance
  let o := DesignatedTransferParagraphs.statement (paymentCase a 200 12).history
  let result := o.transfer.result
  let proposal := {o with transfer := {o.transfer with result :=
    {result with remaining := {result.remaining with delayInterest := reportedBalance}}}}
  reviewWithInterest a interestHistory 7 8 9 200 (bankResult a) proposal

private def countChecks (result : Option Bool) :=
  (ParagraphReview.paragraphs.filter fun p =>
    (reviewedInterest 20 15 p).toOption == some result).length

#guard countChecks (some true) == 6
#guard countChecks none == 99
example : reviewedInterest 20 19 ⟨.liability,3⟩ = .ok (some false) ∧
    reviewedInterest 24 19 ⟨.liability,3⟩ = .error .scope := ⟨rfl,rfl⟩

private def useTerms : UseTerms :=
  ⟨10,.revised (some .agreement),fun _ => ⟨.common,none,some 3650,none⟩,.noClause,.exact⟩

private def reviewedPeriod :=
  let a := matchedSample 20
  let closed := (closeForWire a useTerms).toOption.join
  closed.map fun c =>
    let next := afterPeriod a c
    let o := DesignatedTransferParagraphs.statement (paymentCase next 200 12).history
    (o,periodReview a useTerms interestHistory 7 8 9 200 (bankResult next) o)

#guard (reviewedPeriod.map fun x =>
  (x.1.transfer.result.remaining.principal,x.1.transfer.result.remaining.delayInterest)) == some (19,20)
#guard (reviewedPeriod.map fun x => (ParagraphReview.paragraphs.filter fun p =>
  (x.2 p).toOption == some (some true)).length) == some 7
#guard (reviewedPeriod.map fun x => (ParagraphReview.paragraphs.filter fun p =>
  (x.2 p).toOption == some none).length) == some 98
example : (closeForWire (matchedSample 20) {useTerms with calendar := fun _ => ⟨.common,none,none,none⟩}) =
    .error .rateMissing := rfl

private def missingRate : UseTerms := {useTerms with calendar := fun _ => ⟨.common,none,none,none⟩}

private def partialReview (a : Assessment (History sales Nat String) Reading) (b : Outcome String) :=
  let entry := DesignatedTransferParagraphs.statement (paymentCase a 200 12).history
  periodReview a missingRate interestHistory 7 8 9 200 b entry

example : let a := matchedSample 20
    partialReview a (bankResult a) ⟨.liability,0⟩ = .ok none ∧
    partialReview a (bankResult a) ⟨.performance,11⟩ = .error (.use .rateMissing) ∧
    partialReview a (bankResult a) ⟨.performance,9⟩ = .error (.use .rateMissing) ∧
    partialReview a {bankResult a with place := "Москва"} ⟨.performance,9⟩ = .ok (some false) :=
  ⟨rfl,rfl,rfl,rfl⟩

example : let gap := sample 2 .sarbash 13 .first
    let early := sample 2 .plenum54 12 .first
    partialReview gap (bankResult gap) ⟨.performance,9⟩ = .ok (some true) ∧
    partialReview gap {bankResult gap with day := some (some 13)} ⟨.performance,9⟩ = .ok (some false) ∧
    partialReview early (bankResult early) ⟨.performance,9⟩ = .ok none ∧
    partialReview early {bankResult early with day := some (some 12)} ⟨.performance,9⟩ = .ok (some false) :=
  ⟨rfl,rfl,rfl,rfl⟩

#guard (ParagraphReview.paragraphs.filter fun p =>
  ((partialReview (matchedSample 20) (bankResult (matchedSample 20)) p).toOption == some none)).length == 98

private def reviewBalances (first second excess : Nat) :=
  let a := matchedSample 20
  let entry := DesignatedTransferParagraphs.statement (paymentCase a 200 12).history
  let proposal := {entry with accounts := fun k => match k with
    | .debt .first => first | .debt .second => second | .unapplied => excess}
  periodReview a missingRate interestHistory 7 8 9 200 (bankResult a) proposal ⟨.termination,1⟩

example : reviewBalances 39 9000 0 = .error (.use .rateMissing) ∧
    impliedInterest 17020 17005 39 0 = 24 ∧
    reviewBalances 39 8999 0 = .ok (some false) ∧
    reviewBalances 14 9000 0 = .ok (some false) ∧
    reviewBalances 39 9000 1 = .ok (some false) := ⟨rfl,rfl,rfl,rfl,rfl⟩

private def shiftedPrincipal : DesignatedTransferParagraphs.Outcome :=
  let entry := statementForAmount (matchedSample 20) 200 12 24
  let settled := entry.transfer.result
  let debt := {settled.remaining with principal := 18,delayInterest := 21}
  {entry with transfer := {entry.transfer with result := {settled with remaining := debt}}}

private def consistentStatement := statementForAmount (matchedSample 20) 200 12 24

#guard dischargeFits (matchedSample 20) shiftedPrincipal
#guard shiftedPrincipal.transfer.result.remaining.total == 39
#guard (reconcileStatement (matchedSample 20) 200 12 shiftedPrincipal).isNone
#guard (checkStatement (matchedSample 20) missingRate 200 shiftedPrincipal).toOption == some (some false)
#guard (checkStatement (matchedSample 20) useTerms 200 consistentStatement).toOption == some (some true)
#guard (checkStatement (matchedSample 20) useTerms 200 shiftedPrincipal).toOption == some (some false)
private def rateStillMissing := match checkStatement (matchedSample 20) missingRate 200 consistentStatement with
  | .error .rateMissing => true
  | _ => false

#guard rateStillMissing

example : let a := matchedSample 20
    let entry := DesignatedTransferParagraphs.statement (paymentCase a 200 12).history
    let wrong := {entry with accounts := fun k => match k with
      | .debt .second => 8999 | _ => entry.accounts k}
    (⟨.performance,9⟩,⟨.termination,1⟩) ∈ ParagraphFields.conflictsAt (balanceReports (bankResult a) wrong) Side.second := by
  exact (ParagraphFields.conflict_exact ..).mpr ⟨9000,8999,rfl,rfl,by decide⟩

/-- Для одной банковской выписки предложены две версии остатка по второму
договору. Незаполненные параграфы не добавляют условий к этому тесту. -/
private def proposedBalances (p : Paragraphs.Paragraph) :
    List (ParagraphFields.Report Side (fun _ => Nat)) :=
  let a := matchedSample 20
  let entry := DesignatedTransferParagraphs.statement (paymentCase a 200 12).history
  let wrong := {entry with accounts := fun k => match k with
    | .debt .second => 8999 | _ => entry.accounts k}
  match p with
  | ⟨.termination,⟨1,_⟩⟩ => [balanceReports (bankResult a) wrong p,balanceReports (bankResult a) entry p]
  | _ => [balanceReports (bankResult a) entry p]

private def bankAlternatives :=
  (ParagraphFields.choices [.first,.second] proposedBalances ParagraphReview.paragraphs (fun _ => none)).map
    (fun r => (r .first,r .second))

#guard bankAlternatives == [(some 15,some 9000)]

end Obligations.Audit.WireTransferParagraphs
