import Obligations.CurrencyPayment

/-! Казусы к § 11, с. 74–76. Все значения курсов учебные. -/

namespace Obligations.CurrencySale
open CurrencyClause CurrencyPayment

private def euro := DebtUnit.foreignCurrency "EUR"
private def evidence : Evidence where
  official unit day :=
    if unit = euro then
      match day with
      | 8 => .centralBank ⟨884, 10, by decide, by decide⟩
      | 12 => .centralBank ⟨905, 10, by decide, by decide⟩
      | 13 => .centralBank ⟨95, 1, by decide, by decide⟩
      | 14 => .centralBank ⟨9625, 100, by decide, by decide⟩
      | _ => .missing
    else .missing
  special source unit day :=
    if source = .byAgreement ∧ unit = euro ∧ day = 8 then
      .proven ⟨89, 1, by decide, by decide⟩
    else .undetermined

private def sale (clause : Clause) (amount := 12000) : Sale String Nat Price :=
  ⟨"продавец", "покупатель", 17, ⟨amount, clause⟩⟩
private def indexed := sale (.equivalent euro {})
private def incoming (day kopecks : Nat) : Transfer Nat String :=
  ⟨⟨1, 1, "Пермь", none, some day⟩, ⟨.rubles, kopecks⟩, none⟩
private def first : Transfer Nat String :=
  ⟨⟨1, 2, "Пермь", some 12, some 13⟩, ⟨.rubles, 362000⟩, none⟩
private def second := incoming 14 770000

/-- Межбанковский платёж первого дня погашает 40 евро по 90,50.
Второй платёж погашает оставшиеся 80 евро по 96,25. -/
example :
    balanceAsOf indexed evidence [first, second] 11 = .ok ⟨12000, 0⟩ ∧
    balanceAsOf indexed evidence [first, second] 12 = .ok ⟨8000, 0⟩ ∧
    claimAsOf indexed evidence [first, second] 13 =
      .ok (some ⟨"покупатель", "продавец", .perform ⟨.rubles, 760000⟩⟩) ∧
    balanceAsOf indexed evidence [first, second] 14 = .ok ⟨0, 0⟩ ∧
    claimAsOf indexed evidence [first, second] 14 = .ok none ∧
    indexed.delivery.MatchesClaim "покупатель" "продавец" (.perform (.transferOwnership 17)) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩

private def amountOn (c : Clause) (day : Nat) :=
  (claimOn (sale c) evidence ⟨12000, 0⟩ day).map
    (fun o => o.map (fun d => d.content))

example :
    let onShipment : Valuation := { date := fun _ => 8 }
    let agreed : Valuation := { source := .byAgreement, date := fun _ => 8 }
    amountOn (.equivalent euro onShipment) 14 = .ok (some (.perform ⟨.rubles, 1060800⟩)) ∧
    amountOn (.equivalent euro agreed) 14 = .ok (some (.perform ⟨.rubles, 1068000⟩)) ∧
    amountOn (.foreignDebtPaymentUnspecified "EUR" {}) 14 =
      .ok (some (.perform ⟨.rubles, 1155000⟩)) ∧
    amountOn (.foreignPayment "EUR" .permittedByLaw {}) 14 =
      .ok (some (.perform ⟨.foreignCurrency "EUR", 12000⟩)) ∧
    amountOn (.foreignPayment "EUR" .invalidButContractSurvivesUnperformed {}) 14 =
      .ok (some (.perform ⟨.rubles, 1155000⟩)) ∧
    amountOn (.foreignPayment "EUR" .undetermined {}) 14 = .error .foreignClauseUndetermined ∧
    amountOn (.foreignPayment "EUR" .contractDoesNotSurvive {}) 14 = .error .contractCannotBeAssumed := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example :
    let effective := sale (.foreignPayment "EUR" .permittedByLaw {})
    let inEuro := { first with paid := ⟨.foreignCurrency "EUR", 4000⟩ }
    balanceAsOf effective evidence [inEuro] 12 = .ok ⟨8000, 0⟩ ∧
    balanceAsOf effective evidence [first] 12 = .error .wrongMedium ∧
    balanceAsOf indexed evidence [inEuro] 12 = .error .wrongMedium ∧
    balanceAsOf indexed evidence [second, first] 14 = .error .outOfOrder ∧
    balanceAsOf indexed evidence [first, second, incoming 15 17] 15 = .ok ⟨0, 17⟩ := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- День 12. Одна сотая евро стоит 90,5 копейки. Стороны согласовали
конкретную погашаемую часть и округление её рублёвой оценки до копейки. -/
example :
    let rounded := sale (.equivalent euro { rounding := .agreedHalfUp })
    let tender := { incoming 12 91 with installment := some 1 }
    balanceAsOf rounded evidence [tender] 12 = .ok ⟨11999, 0⟩ ∧
    balanceAsOf indexed evidence [tender] 12 = .error .paymentRoundingNeeded ∧
    balanceAsOf rounded evidence [incoming 12 91] 12 = .ok ⟨⟨2171818, 181, by decide⟩, 0⟩ ∧
    balanceAsOf rounded evidence [incoming 12 91, incoming 13 1139904] 13 = .ok ⟨0, 0⟩ ∧
    balanceAsOf rounded evidence [{ tender with paid := ⟨.rubles, 90⟩ }] 12 =
      .error .installmentMismatch := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

example :
    let v : Valuation := { source := .byAgreement }
    let unit := DebtUnit.conventional "у.е."
    let facts : Evidence := {
      official := fun _ _ => .unquotedWithCross ⟨3, 2, by decide, by decide⟩ ⟨80, 1, by decide, by decide⟩
      special := fun _ _ _ => .courtFoundInsufficient }
    (v.rateOn facts unit 12).bind (fun r => r.quote 10 .exact) = .ok 1200 ∧
    v.rateOn evidence unit 12 = .error .rateEvidenceMissing ∧
    amountOn (.equivalent euro {}) 15 = .error .rateEvidenceMissing := by exact ⟨rfl, rfl, rfl⟩

example :
    let original : Sale String Nat := ⟨"продавец", "покупатель", 17, 120⟩
    let same := inKopecks original
    same.delivery = original.delivery ∧
    claimAsOf same evidence [incoming 15 10000] 15 =
      .ok (some ⟨original.payment.debtor, original.payment.creditor, .perform ⟨.rubles, 2000⟩⟩) := by
  exact ⟨rfl, rfl⟩

end Obligations.CurrencySale
