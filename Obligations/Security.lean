import Obligations.RecipientPayment
import Obligations.PerformanceTerm

/-! Сарбаш, гл. 3, § 1, с. 120–125. Основание долга, срок требования
и действительность конкретного обеспечения проверяются по отдельности. -/
namespace Obligations.Security
open RecipientPayment PerformanceTerm

inductive Basis where
  | contract | restitution
  deriving DecidableEq

structure Position (Id Party : Type) where
  id : Id
  debtor : Party
  creditor : Party
  basis : Basis
  balance : Nat
  due : Nat
  withinBalance : due ≤ balance

variable {Id Party Act Work : Type}

def Position.claim (p : Position Id Party) (pay : Nat → Act) :=
  Money.paymentDuty p.debtor p.creditor pay p.due

/-- Все записи выражены в одной денежной единице. В платежах учитываем
лишь суммы, отнесённые к основной сумме этого долга. -/
def totalBy (events : List AmountOnDay) (day : Nat) : Nat :=
  events.foldl (fun total e => if e.day ≤ day then total + e.amount else total) 0

structure Installments (Id Party : Type) where
  id : Id
  debtor : Party
  creditor : Party
  openedOn : Nat
  principal : Nat
  schedule : List AmountOnDay
  accountsForPrincipal : (schedule.map AmountOnDay.amount).foldl (· + ·) 0 = principal
  payments : List AmountOnDay

/-- Товар уже передан. График из договора покрывает цену именно этой продажи. -/
def Installments.ofSale (s : Sale Party Item) (id : Id) (deliveredOn : Nat)
    (schedule payments : List AmountOnDay)
    (priceMatches : (schedule.map AmountOnDay.amount).foldl (· + ·) 0 = s.priceRubles) :
    Installments Id Party :=
  ⟨id, s.payment.debtor, s.payment.creditor, deliveredOn, s.priceRubles, schedule, priceMatches, payments⟩

/-- Возврат уже полученной части цены учтён на дату расчёта и восстанавливает
долг в соответствующей части. Исходные записи о платежах сохраняются. -/
def Installments.positionAfterReturns (a : Installments Id Party) (day returned : Nat) : Position Id Party :=
  let paid := totalBy a.payments day - returned
  let balance := if day < a.openedOn then 0 else a.principal - paid
  let due := min balance (totalBy a.schedule day - paid)
  ⟨a.id, a.debtor, a.creditor, .contract, balance, due, Nat.min_le_left ..⟩

def Installments.position (a : Installments Id Party) (day : Nat) : Position Id Party :=
  a.positionAfterReturns day 0

inductive LoanStatus where
  | binding
  | invalid (returnTerm : Term)

/-- Рассматривается один транш денежного займа. Основной долг по графику
равен сумме, фактически полученной в день openedOn. Очередность возвратов —
сначала наиболее ранняя часть основной суммы. Иных начислений в графике нет. -/
def loanPosition (a : Installments Id Party) (status : LoanStatus) (calendar : Calendar) (day : Nat) :
    Position Id Party :=
  let original := a.position day
  match status with
  | .binding => original
  | .invalid term =>
    let payable := match term.schedule calendar day with
      | .determined w => decide (w.last ≤ day)
      | _ => false
    ⟨a.id, a.debtor, a.creditor, .restitution, original.balance,
      if payable then original.balance else 0, by split <;> simp⟩

theorem restitutionIndependentOfSchedule (a : Installments Id Party) (alternative : List AmountOnDay)
    (samePrincipal : (alternative.map AmountOnDay.amount).foldl (· + ·) 0 = a.principal)
    (term : Term) (cal : Calendar) (day : Nat) :
    loanPosition {a with schedule := alternative, accountsForPrincipal := samePrincipal}
      (.invalid term) cal day = loanPosition a (.invalid term) cal day := rfl

inductive OtherSource where | law | agreement deriving DecidableEq
inductive Method where
  | penalty | pledge | retention | surety | independentGuarantee | earnest | securityPayment
  | other (source : OtherSource) (name : String)
  deriving DecidableEq

structure Instrument (Id : Type) where
  securedId : Id
  method : Method
  effective : Bool
  /-- Предел охватываемой основной суммы; самостоятельные расходы, проценты
  и размер санкции по конкретному нарушению сюда не входят. -/
  principalLimit : Option Nat := none
  penaltyAgreedForRestitution : Bool := false
  penaltyAgreedForContract : Bool := true

def Instrument.recognizes [DecidableEq Id] (i : Instrument Id) (debt : Id) (basis : Basis) : Bool :=
  i.effective && i.securedId = debt && (i.method != .penalty || match basis with
    | .contract => i.penaltyAgreedForContract
    | .restitution => i.penaltyAgreedForRestitution)

inductive Backing where
  | absent
  | accessory (basis : Basis) (coveredPrincipal : Nat)
  | independentTerms
  deriving DecidableEq

/-- Обеспеченность оставшейся основной суммы. Уже возникшие санкции,
проценты и отдельное собственное обязательство гаранта рассчитываются отдельно. -/
def Instrument.backing [DecidableEq Id] (i : Instrument Id) (p : Position Id Party) : Backing :=
  if !i.recognizes p.id p.basis then .absent
  else if i.method = .independentGuarantee then .independentTerms
  else
    let covered := i.principalLimit.elim p.balance (min p.balance)
    if covered = 0 then .absent else .accessory p.basis covered

theorem invalidSecurityLeavesPrincipal [DecidableEq Id] (i : Instrument Id) (p : Position Id Party)
    (pay : Nat → Act) (invalid : i.effective = false) :
    (p.claim pay, i.backing p) = (Money.paymentDuty p.debtor p.creditor pay p.due, .absent) := by
  simp [Position.claim, Instrument.backing, Instrument.recognizes, invalid]

/-- Инструмент может обеспечивать весь ещё не погашенный долг, даже если
пока наступил срок только одного платежа. -/
theorem validSuretyCoversBalance [DecidableEq Id] (p : Position Id Party) (positive : 0 < p.balance) :
    (Instrument.mk p.id .surety true none false true).backing p = .accessory p.basis p.balance := by
  simp [Instrument.backing, Instrument.recognizes, Nat.ne_of_gt positive]

/-- Для правила ст. 319.1 при одной действующей мере. При частичном покрытии
или независимой гарантии нужны дополнительные данные об объёме обеспечения. -/
def Instrument.allocationStatus [DecidableEq Id] (i : Instrument Id) (p : Position Id Party) :
    Option PaymentAllocation.Security :=
  match i.backing p with
  | .absent => some .unsecured
  | .independentTerms => none
  | .accessory _ covered =>
      if i.method = .penalty then some .penaltyOnly
      else if covered = p.balance then some .securedOtherwise else none

/-- Форма ипотеки проверяется с учётом обязательности нотариального
удостоверения именно в этом деле. Прочие условия ипотеки установлены. -/
def mortgageForm (written notarizationRequired notarized : Bool) : Bool :=
  written && (!notarizationRequired || notarized)

/-- Новация задолженности по аренде в обязанность ремонта. По сохранённой
оговорке деньги удерживаются в обеспечение будущего денежного требования
об убытках от ремонта. Условия зачёта и окончания периода уже определены. -/
structure RepairNovation (Party Work : Type) where
  tenant : Party
  landlord : Party
  repair : Work
  oldRent : Nat
  deposit : Nat
  effectiveOn : Nat
  carryDeposit : Bool

inductive RepairStatus where
  | pending | accepted | ongoingWithLoss (establishedLoss : Nat)
  | endedWithLoss (establishedLoss : Nat)

structure RepairAccounts (Party Work : Type) where
  rentClaim : Option (Obligation Party Nat)
  repairDuty : Option (Obligation Party Work)
  held : Nat
  creditedToLoss : Nat
  refundable : Nat
  lossClaim : Option (Obligation Party Nat)

/-- В обеспечение имеется held единиц. В исполнение конкретного долга можно
отнести лишь доступную сумму в пределах его непогашенного размера. -/
structure Draw where
  credited : Nat
  heldAfter : Nat
  debtAfter : Nat
  deriving DecidableEq

def draw (held debt : Nat) : Draw :=
  let credited := min held debt
  ⟨credited,held-credited,debt-credited⟩

theorem drawConserves (held debt : Nat) :
    let d := draw held debt
    d.heldAfter + d.credited = held ∧ d.debtAfter + d.credited = debt := by
  simp [draw] <;> omega

def RepairNovation.accounts (n : RepairNovation Party Work) (day : Nat) (repair : RepairStatus) :
    RepairAccounts Party Work :=
  if day < n.effectiveOn then
    ⟨Money.paymentDuty n.tenant n.landlord id n.oldRent, none, n.deposit, 0, 0, none⟩
  else
    match repair with
    | .pending =>
      ⟨none, some ⟨n.tenant, n.landlord, .perform n.repair⟩,
        if n.carryDeposit then n.deposit else 0, 0, if n.carryDeposit then 0 else n.deposit, none⟩
    | .accepted => ⟨none, none, 0, 0, n.deposit, none⟩
    | .ongoingWithLoss loss =>
      let credit := if n.carryDeposit then (draw n.deposit loss).credited else 0
      ⟨none, some ⟨n.tenant, n.landlord, .perform n.repair⟩,
        if n.carryDeposit then n.deposit - credit else 0, credit,
        if n.carryDeposit then 0 else n.deposit, Money.paymentDuty n.tenant n.landlord id (loss - credit)⟩
    | .endedWithLoss loss =>
      let credit := if n.carryDeposit then (draw n.deposit loss).credited else 0
      ⟨none, none, 0, credit, n.deposit - credit, Money.paymentDuty n.tenant n.landlord id (loss - credit)⟩

theorem depositAccounted (n : RepairNovation Party Work) (day : Nat) (repair : RepairStatus) :
    let a := n.accounts day repair
    a.held + a.creditedToLoss + a.refundable = n.deposit := by
  cases repair <;> by_cases h : day < n.effectiveOn <;> cases keep : n.carryDeposit <;>
    simp [RepairNovation.accounts, draw, h, keep] <;> omega

end Obligations.Security
