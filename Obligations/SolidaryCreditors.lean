import Obligations.PluralObligation
import Obligations.UnilateralExercise
import Obligations.DatedDuty

/-! Сарбаш, гл. 2, § 23, с. 101–104. Один должник, солидарные кредиторы.
Требования предъявляются на весь непогашенный остаток. -/

namespace Obligations.SolidaryCreditors
open PluralObligation

variable {n face : Nat} {Party Act : Type}
abbrev External (n face : Nat) := Account (Exposure.solidaryCreditors (n := n) (face := face))

/-- Общая дата наступления обязанности и действующие индивидуальные отсрочки.
Для каждой отсрочки известен круг кредиторов, к которым она применима. -/
structure Terms (n : Nat) where
  dueDay : Nat
  deferredUntil : Fin n → Nat := fun _ => 0

def Terms.dueFor (t : Terms n) (i : Fin n) (day : Nat) : Bool :=
  decide (max t.dueDay (t.deferredUntil i) ≤ day)

def moneyClaim (a : External n face) (p : Parties Party n) (pay : Nat → Act)
    (t : Terms n) (i : Fin n) (day : Nat) : Option (Obligation Party Act) :=
  if t.dueFor i day then a.claim p pay i else none

structure Demand (n : Nat) where
  claimant : Fin n
  delivery : UnilateralExercise.Delivery
  otherwiseEffective : Bool := true

inductive Direction (n : Nat) where
  | free
  | one (claimant : Fin n)
  | competing
  deriving DecidableEq

private def Direction.add (s : Direction n) (i : Fin n) : Direction n :=
  match s with
  | .free => .one i
  | .one j => if i = j then s else .competing
  | .competing => .competing

/-- Действующие требования на момент передачи. Для событий в один день в
список включены только уже предъявленные к этому моменту требования.
Преждевременное требование в этих казусах нужно предъявить заново. -/
def direction (t : Terms n) (notices : List (Demand n)) (day : Nat) : Direction n :=
  notices.foldl (fun s d =>
    match d.delivery.day with
    | some whenDelivered => if whenDelivered ≤ day && t.dueFor d.claimant whenDelivered &&
        d.otherwiseEffective then s.add d.claimant else s
    | none => s) .free

inductive ReceiptIssue where
  | anotherClaimant | competingDemands | unauthorized
  deriving DecidableEq

/-- Право получить исполнение для данного кредитора и полномочия фактически
принимающего лица проверяются отдельно. Прочие условия исполнения соблюдены. -/
def checkRecipient [DecidableEq Party] (p : Parties Party n) (route : Direction n)
    (forWhom : Fin n) (actual : Party) (authority : ProperRecipient.Authority) :
    Except ReceiptIssue Unit := do
  match route with
  | .free => pure ()
  | .one j => if j ≠ forWhom then throw .anotherClaimant
  | .competing => throw .competingDemands
  if actual ≠ p.member forWhom && !authority.bindsCreditor then throw .unauthorized

structure Receipt (n : Nat) where
  receiver : Fin n
  credited : Nat

structure Payment (n face : Nat) where
  account : External n face
  receipt : Receipt n
  excess : Nat

def receive [DecidableEq Party] (a : External n face) (p : Parties Party n)
    (t : Terms n) (notices : List (Demand n)) (day : Nat) (forWhom : Fin n) (actual : Party)
    (authority : ProperRecipient.Authority) (amount : Nat) : Except ReceiptIssue (Payment n face) := do
  checkRecipient p (direction t notices day) forWhom actual authority
  let credited := a.creditable forWhom amount
  return ⟨a.post forWhom amount, ⟨forWhom, credited⟩, amount - credited⟩

theorem receiptClosesAll (a : External n face) (i j : Fin n) (cash : Nat)
    (enough : a.remaining ≤ cash) : (a.post i cash).claimAmount j = 0 := by
  have h := a.conserved i cash
  have applied : a.creditable i cash = a.remaining := by
    simp [Account.creditable, Account.claimAmount, Nat.min_eq_right enough]
  change (a.post i cash).remaining = 0
  omega

/-- Развёрстка конкретного поступления. Разрешённая разбивка охватывает
ровно зачтённую сумму. Получатель сразу удерживает свою долю. -/
structure Distribution (r : Receipt n) where
  private mk ::
  shares : Division n r.credited
  book : Account (.severalCreditors shares)

def distribute (r : Receipt n) (shares : Division n r.credited) : Distribution r :=
  ⟨shares, (Account.start (.severalCreditors shares)).post r.receiver (shares.amount r.receiver)⟩

def Distribution.claim {r : Receipt n} (s : Distribution r) (p : Parties Party n)
    (pay : Nat → Act) (i : Fin n) : Option (Obligation Party Act) :=
  Money.paymentDuty (p.member r.receiver) (p.member i) pay (s.book.claimAmount i)

def Distribution.forward {r : Receipt n} (s : Distribution r) (i : Fin n) (cash : Nat) :
    Distribution r := {s with book := s.book.post i cash}

/-- Одна неделимая вещь для нескольких покупателей. Для каждого требования
берём одну общую историю передачи этой вещи. -/
def itemDuty (p : Parties Party n) (content : Content Act) (t : Terms n) (i : Fin n)
    (history : PerformanceHistory) : DatedDuty Party Act :=
  ⟨⟨p.opposite, p.member i, content⟩, max t.dueDay (t.deferredUntil i), history⟩

def deliverItem [DecidableEq Party] (history : PerformanceHistory) (p : Parties Party n)
    (t : Terms n) (notices : List (Demand n)) (day : Nat) (forWhom : Fin n) (actual : Party)
    (authority : ProperRecipient.Authority) : Except ReceiptIssue PerformanceHistory := do
  match history with
  | .fulfilled _ => return history
  | .pending =>
      checkRecipient p (direction t notices day) forWhom actual authority
      return .fulfilled ⟨day, true⟩

end Obligations.SolidaryCreditors
