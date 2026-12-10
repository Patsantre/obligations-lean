import Obligations.MaintenancePayments

/-! Казусы к гл. 2, §§ 13–15. Суммы и даты учебные. -/

namespace Obligations.MaintenanceExamples
open MaintenanceIndexation MaintenancePayments PaymentAllocation

private def regional (n : Nat) (pos : 0 < n) : Minimum := ⟨.set ⟨n, pos⟩, none⟩
private def initial := regional 2000000 (by decide)
private def increased := regional 2200000 (by decide)
private def growth := Method.subsistence initial increased 0
private def price (method : Method) (terms : Option Nat := none) :=
  installmentAmount .injuryToLifeOrHealth 3000000 method terms

example :
    price growth = .ok 3300000 ∧
    price growth (some 3250000) = .ok 3300000 ∧
    price growth (some 3500000) = .ok 3500000 ∧
    price (.subsistence initial initial 3300000) = .ok 3300000 ∧
    price (.specialStatute ⟨104, 100, by decide, by decide⟩) = .ok 3120000 ∧
    installmentAmount .otherPayment 3000000 growth = .error .outsideArticle318 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example :
    let federal : Minimum := ⟨.notEstablished, some ⟨2200000, by decide⟩⟩
    let originalFederal : Minimum := ⟨.notEstablished, some ⟨2000000, by decide⟩⟩
    let rule := Method.subsistence originalFederal federal 0
    installmentAmount .otherDirectSupport 800000 rule = .ok 880000 ∧
    installmentAmount .injuryToLifeOrHealth 800000
      (.subsistence originalFederal federal 2000000) = .ok 2200000 ∧
    price (.subsistence initial ⟨.unknown, federal.federal⟩ 0) = .error .regionalStatusUnknown ∧
    price (.subsistence initial ⟨.notEstablished, none⟩ 0) = .error .federalMinimumMissing ∧
    installmentAmount .otherDirectSupport 1 (.subsistence (regional 2 (by decide)) (regional 3 (by decide)) 0) =
      .error .roundingNeeded := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

example :
    subsistenceSchedule .injuryToLifeOrHealth 3000000 initial
      [initial, increased, regional 2100000 (by decide), regional 2220000 (by decide)] =
      .ok [3000000, 3300000, 3300000, 3330000] := rfl

private def award : Award String := {
  payer := "причинитель вреда"
  recipient := "потерпевшая"
  purpose := .injuryToLifeOrHealth
  initialAmount := 3000000
  first := { dueDay := 10, method := .subsistence initial initial 0 }
  second := { dueDay := 40, method := growth }
  successive := by decide }

private def wire (day amount : Nat) (direction : Direction Side) : Transfer Nat String :=
  ⟨⟨1, 2, "банк получателя", some day, some (day + 1)⟩, amount, direction⟩

private def january := wire 10 3000000 (.atPayment .first)
private def february := wire 41 3000000 (.atPayment .second)
private def supplement := wire 45 300000 (.atPayment .second)
private def claim (kopecks : Nat) := some (Obligation.mk award.payer award.recipient (.perform kopecks))

/-- Тот же перевод учитывается на дату межбанковского зачисления.
Погашенный первый период сохраняет свой размер при повышении второго. -/
example :
    let payments := [january, february, supplement]
    award.claimAsOf payments .second 39 = .ok none ∧
    award.claimAsOf payments .second 40 = .ok (claim 3300000) ∧
    award.claimAsOf payments .second 41 = .ok (claim 300000) ∧
    award.claimAsOf payments .first 41 = .ok none ∧
    award.claimAsOf payments .second 45 = .ok none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Если в день 41 остаются обе выплаты, назначение меняет судьбу
одних и тех же 30 000 рублей. В отдельном варианте по второму периоду
взысканы также 100 рублей издержек получения исполнения. -/
example :
    let noDirection := [wire 41 3000000 .absent]
    let withCosts := { award with second := { award.second with collectionCosts := 10000 } }
    award.claimAsOf noDirection .first 41 = .ok none ∧
    award.claimAsOf noDirection .second 41 = .ok (claim 3300000) ∧
    award.claimAsOf [february] .first 41 = .ok (claim 3000000) ∧
    award.claimAsOf [february] .second 41 = .ok (claim 300000) ∧
    withCosts.claimAsOf [february] .second 41 = .ok (claim 310000) ∧
    award.ledgerThrough [wire 41 4000000 (.atPayment .second)] 41 =
      .ok ⟨⟨0, 3300000⟩, 700000⟩ := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example :
    let unknown := { award with second := { award.second with method := .subsistence initial ⟨.unknown, none⟩ 0 } }
    unknown.claimAsOf [january] .first 41 = .ok none ∧
    unknown.claimAsOf [january] .second 41 = .error (.indexation .regionalStatusUnknown) ∧
    award.ledgerThrough [wire 39 100 (.atPayment .second)] 39 = .error .advanceNeedsTerms ∧
    award.ledgerThrough [february, january] 41 = .error .paymentsOutOfOrder := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end Obligations.MaintenanceExamples
