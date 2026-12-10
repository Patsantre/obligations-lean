import Obligations.PerformanceCosts
import Obligations.TimingOfSale

/-! Сарбаш, гл. 2, § 10, с. 69–74. Место исполнения по ст. 316 ГК РФ. -/

namespace Obligations.PlaceOfPerformance

inductive Source where
  | law | otherLegalAct | contract | custom | natureOfDuty

inductive Kind (Place : Type) where
  | immovable (site : Place)
  | withCarriage (handoverToFirstCarrier : Place)
  | businessGoods (productionOrStorage : Place) (knownToCreditorAtFormation : Bool)
  | cash
  | wire (creditorBankOffice : Place)
  | other

/-- Адреса при возникновении обязанности. Для гражданина берётся место
жительства, для организации — место нахождения. Специальное основание,
если оно есть, уже установлено с учётом его применимости к обязанности. -/
def initialPlace (duty : Obligation Party Act) (address : Party → Place)
    (kind : Kind Place) (special : Option (Source × Place) := none) : Place :=
  match special with
  | some (_, place) => place
  | none =>
    match kind with
    | .immovable site | .withCarriage site | .wire site => site
    | .businessGoods site true => site
    | .cash => address duty.creditor
    | .businessGoods _ false | .other => address duty.debtor

/-- Установлен факт юридически действующего изменения места после возникновения
обязанности. effectiveDay — день, с которого новое место применимо в казусе. -/
structure Change (original : Place) where
  destination : Place
  different : destination ≠ original
  effectiveDay : Nat
  causedBy : PerformanceCosts.Role

def Change.placeOn {original : Place} (c : Change original) (day : Nat) : Place :=
  if c.effectiveDay ≤ day then c.destination else original

/-- Издержки другой стороны причинно связаны с изменением. Используем
распределение расходов из § 3 и того же должника и кредитора. -/
def Change.additionalCostBearer {original : Place} (c : Change original)
    (duty : Obligation Party Act) : Party :=
  match c.causedBy with
  | .debtor => PerformanceCosts.bearsExpense duty .extraAcceptanceCausedByDebtor
  | .creditor => PerformanceCosts.bearsExpense duty .extraPerformanceCausedByCreditor

def Change.additionalRiskBearer {original : Place} (c : Change original)
    (duty : Obligation Party Act) : Party :=
  match c.causedBy with
  | .debtor => duty.debtor
  | .creditor => duty.creditor

theorem sameBearerForConsequencesOfChange {original : Place} (c : Change original)
    (duty : Obligation Party Act) : c.additionalCostBearer duty = c.additionalRiskBearer duty := by
  cases c with
  | mk dest different effective who => cases who <;> rfl

/-- Одна попытка передачи. Факт состоявшейся и юридически зачтённой полной
передачи устанавливается отдельно от времени и места предложения. -/
structure Tender (Place : Type) where
  day : Nat
  place : Place
  completedAndAccepted : Bool

def Tender.assess [DecidableEq Place] (t : Tender Place) (requiredPlace : Place)
    (w : PerformanceTerm.Window) (early : TimingOfSale.EarlyPolicy) :=
  (TimingOfSale.classify w early t.day, decide (t.place = requiredPlace))

def Tender.delivery (t : Tender Place) (s : Sale Party Item) (w : PerformanceTerm.Window) :
    DatedDuty Party (SaleAct Item) :=
  ⟨s.delivery, w.last, TimingOfSale.earlyHistory t.day t.completedAndAccepted⟩

/-- После перемены места предложение по старому адресу может укладываться
в срок. Для возражения о месте достаточно несовпадения адресов. -/
theorem tenderAtFormerPlace [DecidableEq Place] {original : Place} (c : Change original)
    (t : Tender Place) (w : PerformanceTerm.Window) (policy : TimingOfSale.EarlyPolicy)
    (old : t.place = original) (effective : c.effectiveDay ≤ t.day)
    (begun : w.first ≤ t.day) (inTime : t.day ≤ w.last) :
    t.assess (c.placeOn t.day) w policy = (.withinPeriod, false) := by
  simp [Tender.assess, Change.placeOn, effective, old, Ne.symm c.different,
    TimingOfSale.anywhereInPeriod w policy t.day begun inTime]

section Examples

private def sale : Sale String Nat := ⟨"продавец", "покупатель", 17, 120⟩
private def address (party : String) := if party = "продавец" then "Пермь" else "Омск"
private def period : PerformanceTerm.Window := ⟨11, 13, by decide⟩

example :
    initialPlace sale.delivery address (.immovable "Тула") = "Тула" ∧
    initialPlace sale.delivery address (.withCarriage "порт") = "порт" ∧
    initialPlace sale.delivery address (.businessGoods "склад" true) = "склад" ∧
    initialPlace sale.delivery address (.businessGoods "склад" false) = "Пермь" ∧
    initialPlace sale.payment address .cash = "Пермь" ∧
    initialPlace sale.payment address (.wire "филиал") = "филиал" ∧
    initialPlace sale.payment address .other = "Омск" := by decide

private def warehouse := initialPlace sale.delivery address (.businessGoods "Б" true)
  (some (.contract, "А"))

/-- У продавца товар на складе Б, договор предусматривает передачу на А.
В день 12 покупатель отказался на Б. При альтернативном развитии тех же
событий он в тот же день получил вещь в собственность на складе А. -/
example :
    let atB : Tender String := ⟨12, "Б", false⟩
    let atA : Tender String := ⟨12, "А", true⟩
    let early := TimingOfSale.EarlyPolicy.betweenBusinesses none
    atB.assess warehouse period early = (.withinPeriod, false) ∧
    (atB.delivery sale period).DueAndOutstanding 13 ∧
    atA.assess warehouse period early = (.withinPeriod, true) ∧
    ¬ (atA.delivery sale period).DueAndOutstanding 13 := by
  exact ⟨rfl, ⟨by decide, trivial⟩, rfl, fun h => (by decide : ¬ 13 < 12) h.2⟩

example :
    let move : Change warehouse := ⟨"Б", by decide, 13, .creditor⟩
    move.placeOn 12 = "А" ∧ move.placeOn 13 = "Б" ∧
    move.additionalCostBearer sale.delivery = sale.buyer ∧
    move.additionalRiskBearer sale.delivery = sale.buyer ∧
    ({ move with causedBy := .debtor }).additionalCostBearer sale.delivery = sale.seller := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Examples
end Obligations.PlaceOfPerformance
