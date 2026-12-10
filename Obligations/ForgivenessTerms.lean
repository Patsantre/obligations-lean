import Obligations.DelayRemedies
import Obligations.UnilateralExercise
import Obligations.PaymentComponents

namespace Obligations.Discharge
open Subsidiary (Portion)

structure Target (Key Party : Type) where
  contract : Key
  duty : Key
  debtor : Party
  creditor : Party
  deriving DecidableEq

inductive Extent where | whole | part (range : Portion) deriving DecidableEq

structure Leg (Key Party : Type) where
  target : Target Key Party
  extent : Extent
  /-- Отдельный пункт для непоследовательных частей одной обязанности. -/
  entry : Option Key := none
  deriving DecidableEq

end Obligations.Discharge

namespace Obligations.Forgiveness
open Discharge
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)

abbrev Key (Party : Type) (Id : Type := String) := Target Id Party

structure Objection (Party : Type) (Id : Type := String) where
  release : Id
  sender : Party
  addressedTo : Party
  sent : Moment
  /-- Доказано направление кредитору, в том числе устное волеизъявление. -/
  dispatched : Evidence
  deriving DecidableEq

structure Notice (Party : Type) (Id : Type := String) where
  sent : Moment
  delivery : UnilateralExercise.Delivery
  order : Nat := 0
  receivedAsStated : Evidence
  /-- Последний момент разумного срока установлен для конкретного дела. -/
  replyUntil : Moment
  objections : List (Objection Party Id) := []
  checkedThrough : Moment
  deriving DecidableEq

inductive Formation (Party : Type) (Id : Type := String) where
  | signed (when : Moment) (debtorAgreed : Evidence)
  | byNotice (n : Notice Party Id)
  deriving DecidableEq

inductive Statement where | release | onlyWithdrawSuit | onlyLowerFutureRate deriving DecidableEq

structure MoneyParts (Party : Type) (Id : Type := String) where
  costs : Option (Key Party Id) := none
  interest : Option (Key Party Id) := none
  principal : Key Party Id
  /-- Один квалифицированный вид санкции, следующий за основным долгом. -/
  sanction : Option (Key Party Id) := none
  order : PaymentComponents.Priority := PaymentComponents.statutory
  deriving DecidableEq

inductive Coverage (Party : Type) (Id : Type := String) where
  | wholeFamily
  | named (legs : List (Leg Id Party))
  | sum (amount : Nat) (parts : MoneyParts Party Id)
  deriving DecidableEq

structure Release (Party : Type) (Id : Type := String) where
  id : Id
  main : Key Party Id
  accessories : List (Key Party Id) := []
  formation : Formation Party Id
  statement : Statement := .release
  creditorAssented : Evidence
  /-- Идентификация обязанности, полномочия отчуждающего её кредитора и форма. -/
  otherwiseValid : Evidence
  thirdPartyRightsIntact : Evidence
  /-- Установленная воля подарить освобождение. Выгода в другом договоре
  может учитываться при установлении этой воли. -/
  donativeIntent : Evidence
  giftPermitted : Evidence
  coverage : Coverage Party Id := .wholeFamily
  /-- Согласованное условие: полное исполнение указанной обязанности к сроку. -/
  conditionalOnPayment : Option (Key Party Id × Moment) := none
  deriving DecidableEq

/-- Исходные условия сохраняют сумму и порядок её распределения. Конкретные
денежные части определяются по остатку на дату действия документа. -/
inductive Document (Party Id : Type) where
  | single (release : Release Party Id)
  | mutual (id : Id) (left right : Release Party Id)
  deriving DecidableEq

def Document.id {Party Id : Type} : Document Party Id → Id
  | .single a => a.id
  | .mutual id _ _ => id

end Obligations.Forgiveness
