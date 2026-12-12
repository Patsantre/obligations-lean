import Obligations.Surety

/-! Сарбаш, гл. 3, § 8, с. 143–146. Один полностью просроченный долг,
одна валюта. При раздельном поручительстве плательщик получает
права кредитора в объёме исполнения; при совместном действует регресс. -/
namespace Obligations.Surety
open PluralObligation

inductive Undertakings where
  | separate | joint
  deriving DecidableEq

inductive InternalRight where
  | transferredCreditorRights | contributionAccordingToShares
  deriving DecidableEq

def Undertakings.internalRight : Undertakings → InternalRight
  | .separate => .transferredCreditorRights
  | .joint => .contributionAccordingToShares

/-- Совместный характер установлен из договоров или иных доказательств.
Ограничение каждого своей частью определяется соглашением с кредитором. -/
inductive JointCoverage (n face : Nat) where
  | whole
  | divided (shares : Division n face)

def JointCoverage.external (coverage : JointCoverage n face) : Exposure n face :=
  match coverage with
  | .whole => .solidaryDebtors
  | .divided shares => .severalDebtors shares

/-- При платеже должника индекс указывает, какая часть погашена, при
выплате поручителя — кто исполнил. Для общего долга без деления выбор
индекса при платеже должника не влияет на остаток или регресс. -/
inductive Source (n : Nat) where
  | debtor (creditedTo : Fin n)
  | surety (payer : Fin n)

def Source.index : Source n → Fin n
  | .debtor i | .surety i => i

structure JointAccount (coverage : JointCoverage n face) where
  private mk ::
  external : Account coverage.external
  private paidBySurety : Fin n → Nat

def JointAccount.start (coverage : JointCoverage n face) : JointAccount coverage :=
  ⟨Account.start coverage.external, fun _ => 0⟩

def JointAccount.post {coverage : JointCoverage n face} (a : JointAccount coverage)
    (source : Source n) (amount : Nat) : JointAccount coverage :=
  let credited := a.external.creditable source.index amount
  let paid := match source with
    | .debtor _ => a.paidBySurety
    | .surety i => fun j => a.paidBySurety j + (if i = j then credited else 0)
  ⟨a.external.post source.index amount, paid⟩

/-- Фактические расходы поручителя включают только зачтённые кредитором выплаты. -/
def JointAccount.outlay {coverage : JointCoverage n face} (a : JointAccount coverage) (i : Fin n) : Nat :=
  a.paidBySurety i

def JointAccount.creditorClaims {Party : Type} {coverage : JointCoverage n face}
    (a : JointAccount coverage) (p : Parties Party n) (debtor : Party) (i : Fin n) :=
  (Money.paymentDuty debtor p.opposite id a.external.remaining,
   Money.paymentDuty (p.member i) p.opposite id (a.external.claimAmount i))

/-- После полного удовлетворения кредитора расходы единственного платившего
сопоручителя делятся в пропорции внутренних долей. Платёж должника в расходы
поручителя не входит. alreadyReceived относится к расчётам с выбранным адресатом. -/
def JointAccount.contribution {Party : Type} (a : JointAccount (JointCoverage.whole (n := n)
    (face := face))) (shares : Division n face) (p : Parties Party n)
    (payer target : Fin n) (alreadyReceived : Nat) : Except String (Option (Obligation Party Nat)) := do
  if a.external.remaining != 0 then throw "Требуется полное удовлетворение кредитора"
  let paid := a.paidBySurety payer
  if payer = target || paid = 0 then return none
  if sumMembers n a.paidBySurety != paid then
    throw "Требуется распределение расходов между платившими сопоручителями"
  let weighted := paid * shares.amount target
  if weighted % face != 0 then throw "Нужен порядок распределения остатка"
  return Money.paymentDuty (p.member target) (p.member payer) id (weighted / face - alreadyReceived)

theorem fullJointPaymentClosesBoth {Party : Type} (a : JointAccount (JointCoverage.whole (n := n)
    (face := face))) (p : Parties Party n) (debtor : Party) (source : Source n) (target : Fin n) :
    (a.post source a.external.remaining).creditorClaims p debtor target = (none, none) := by
  have h := a.external.fullPaymentReleasesAll source.index target a.external.remaining (Nat.le_refl _)
  change (a.external.post source.index a.external.remaining).remaining = 0 at h
  simp [JointAccount.creditorClaims, JointAccount.post, Account.claimAmount,
    JointCoverage.external, h, Money.paymentDuty]

end Obligations.Surety
