import Obligations.Money
import Obligations.ProperRecipient
import Obligations.SeveralDebtors

/-! Сарбаш, гл. 2, §§ 18–21. Одна сторона состоит из нескольких лиц.
Суммы в одной минимальной денежной единице, срок исполнения наступил. -/

namespace Obligations.PluralObligation

inductive Regime where
  | several | solidary
  deriving DecidableEq

/-- Признаки относятся именно к рассматриваемой обязанности или требованию.
Специальные нормы и действительность условий уже квалифицированы. -/
structure Grounds where
  solidarityByLawOrContract : Bool := false
  indivisiblePerformance : Bool := false
  connectedWithBusiness : Bool := false
  businessPresumptionDisplaced : Bool := false

def Grounds.regime (g : Grounds) : Regime :=
  if g.solidarityByLawOrContract || g.indivisiblePerformance ||
      (g.connectedWithBusiness && !g.businessPresumptionDisplaced)
  then .solidary else .several

/-- Разные индексы обозначают разных участников. -/
structure Parties (Party : Type) (n : Nat) where
  multiple : 2 ≤ n
  member : Fin n → Party
  distinct : ∀ i j, member i = member j → i = j
  opposite : Party
  outside : ∀ i, member i ≠ opposite

def sumMembers : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, amount => amount 0 + sumMembers n (fun i => amount i.succ)

theorem sumConstant (n unit : Nat) : sumMembers n (fun _ => unit) = n * unit := by
  induction n with
  | zero => simp [sumMembers]
  | succ n ih => simp [sumMembers, ih, Nat.succ_mul, Nat.add_comm]

/-- Все доли вместе покрывают ровно исходную сумму, в том числе при неравенстве долей. -/
structure Division (n face : Nat) where
  amount : Fin n → Nat
  covers : sumMembers n amount = face

def Division.equal (n unit : Nat) : Division n (n * unit) :=
  ⟨fun _ => unit, sumConstant n unit⟩

/-- Если поровну в выбранных денежных единицах не делится, нужно установить
порядок распределения остатка. -/
def Division.equal? (n face : Nat) : Option (Division n face) :=
  let share := fun _ : Fin n => face / n
  if h : sumMembers n share = face then some ⟨share, h⟩ else none

inductive Exposure (n face : Nat) where
  | severalDebtors (shares : Division n face)
  | severalCreditors (shares : Division n face)
  | solidaryDebtors
  | solidaryCreditors

/-- Для солидарного требования к должнику внутренние доли можно пока не знать. -/
def debtorExposure (g : Grounds) (n face : Nat) (shares : Option (Division n face)) :
    Option (Exposure n face) :=
  match g.regime with
  | .solidary => some .solidaryDebtors
  | .several => shares.map Exposure.severalDebtors

def creditorExposure (g : Grounds) (n face : Nat) (shares : Option (Division n face)) :
    Option (Exposure n face) :=
  match g.regime with
  | .solidary => some .solidaryCreditors
  | .several => shares.map Exposure.severalCreditors

variable {n face : Nat}

private structure Credit (n : Nat) where
  member : Fin n
  amount : Nat

/-- Один журнал исполнений на весь долг. Запись создаётся после зачтённого
исполнения, с указанием участника, в счёт которого оно принято. -/
structure Account (terms : Exposure n face) where
  private mk ::
  private credits : List (Credit n)

namespace Account
variable {terms : Exposure n face}

def start (terms : Exposure n face) : Account terms := ⟨[]⟩

def received (a : Account terms) : Nat :=
  a.credits.foldr (fun e rest => e.amount + rest) 0

def attributed (a : Account terms) (i : Fin n) : Nat :=
  a.credits.foldr (fun e rest => if e.member = i then e.amount + rest else rest) 0

def remaining (a : Account terms) : Nat := face - a.received

def claimAmount (a : Account terms) (i : Fin n) : Nat :=
  match terms with
  | .severalDebtors shares | .severalCreditors shares => shares.amount i - a.attributed i
  | .solidaryDebtors | .solidaryCreditors => a.remaining

def claim {Party Act : Type} (a : Account terms) (p : Parties Party n) (pay : Nat → Act)
    (i : Fin n) : Option (Obligation Party Act) :=
  match terms with
  | .severalCreditors _ | .solidaryCreditors =>
      Money.paymentDuty p.opposite (p.member i) pay (a.claimAmount i)
  | _ => Money.paymentDuty (p.member i) p.opposite pay (a.claimAmount i)

/-- Для одного уже принятого исполнения. Неиспользованная часть поступления
остаётся доступной для отдельной квалификации. -/
def creditable (a : Account terms) (i : Fin n) (amount : Nat) : Nat :=
  min amount (min (a.claimAmount i) a.remaining)

def post (a : Account terms) (i : Fin n) (amount : Nat) : Account terms :=
  ⟨⟨i, a.creditable i amount⟩ :: a.credits⟩

theorem conserved (a : Account terms) (i : Fin n) (amount : Nat) :
    (a.post i amount).remaining + a.creditable i amount = a.remaining := by
  have bound : a.creditable i amount ≤ a.remaining :=
    Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
  simp only [post, remaining, received, List.foldr] at *
  omega

theorem otherShareUnchanged (a : Account (.severalDebtors shares))
    (i j : Fin n) (different : i ≠ j) (amount : Nat) :
    (a.post i amount).claimAmount j = a.claimAmount j := by
  simp [claimAmount, post, attributed, different]

theorem fullPaymentReleasesAll (a : Account (Exposure.solidaryDebtors (n := n) (face := face)))
    (payer other : Fin n) (amount : Nat) (enough : a.remaining ≤ amount) :
    (a.post payer amount).claimAmount other = 0 := by
  have h := a.conserved payer amount
  have applied : a.creditable payer amount = a.remaining := by
    simp [creditable, claimAmount, Nat.min_eq_right enough]
  change (a.post payer amount).remaining = 0
  omega

/-- Платёж предназначен конкретному долевому кредитору. Полномочие
квалифицировано по отношению к нему и к данной передаче денег. -/
def handTo {Party : Type} [DecidableEq Party] {shares : Division n face}
    (a : Account (.severalCreditors shares)) (p : Parties Party n) (forWhom : Fin n)
    (recipient : Party) (authority : ProperRecipient.Authority) (amount : Nat) :
    Account (.severalCreditors shares) :=
  if recipient = p.member forWhom ∨ authority.bindsCreditor = true
  then a.post forWhom amount else a

/-- Кредитор может обратиться к разным солидарным должникам. Для остатка
важно, получил ли он исполнение по требованию или судебному решению. -/
inductive ExternalEvent (n : Nat) where
  | demand (addressee : Fin n) (requested : Nat)
  | judgment (againstDebtor : Fin n) (awarded : Nat)
  | satisfied (byDebtor : Fin n) (amount : Nat)

def afterEvent (a : Account (Exposure.solidaryDebtors (n := n) (face := face))) :
    ExternalEvent n → Account (Exposure.solidaryDebtors (n := n) (face := face))
  | .demand .. | .judgment .. => a
  | .satisfied i amount => a.post i amount

theorem judgmentPreservesOtherClaim (a : Account (Exposure.solidaryDebtors (n := n) (face := face)))
    (first other : Fin n) (awarded : Nat) :
    (a.afterEvent (.judgment first awarded)).claimAmount other = a.claimAmount other := rfl

/-- Иск в определённом размере: сумма в пределах общего остатка, общее
возражение отсутствует и конкретное требование проходит две проверки § 3. -/
def passesClaimChecks (a : Account (Exposure.solidaryDebtors (n := n) (face := face)))
    (facts : Fin n → SeveralDebtors.ClaimFacts) (commonDefence : Prop)
    (i : Fin n) (amount : Nat) : Prop :=
  0 < amount ∧ amount ≤ a.claimAmount i ∧ ¬ commonDefence ∧ (facts i).PassesTwoChecks

end Account
end Obligations.PluralObligation
