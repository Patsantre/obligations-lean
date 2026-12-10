import Obligations.DamageSources
import Obligations.ContractTransferExamples

namespace Obligations.DamageExamples
open Damages
open Surety (Moment)
private def t (day : Nat) (hour := 12) : Moment := ⟨day,hour⟩
private def yes (day : Nat) := ClaimTransfer.Statutory.Evidence.decided true (t day)
private abbrev F := File String String
private def building := ContractTransferExamples.construction
private def contractor := building.agreement.ref.incoming
private def owner := building.source.counterparty
private def ref : Ref String String := ⟨building.source.contract,"работы","просрочка секций",contractor,owner,t 21 0⟩
private def rub := "рубль"
private def job : Obligation String String := ⟨contractor,owner,.perform "закончить секции"⟩
private def site := PlaceOfPerformance.initialPlace job (fun _ => "Москва") (.immovable "Тула")
private def q (item place : String) (day price : Nat) : Quote String := ⟨item,place,rub,day,price,t day⟩
private def prices : Market String := {place := site,currency := rub,filed := some (t 25),quotes := [
  q "помещение" "Тула" 23 120,q "помещение" "Тула" 25 150,q "помещение" "Тула" 28 180,
  q "помещение" "Москва" 25 900]}
private def trading : Trading := ⟨2400,1400,800,500⟩
private def delivery : Penalty.Incident String String := {
  debtId := "заказ покупателя",debtor := owner,creditor := "покупатель заказчика",basis := .contract,
  breachOn := fun day => if day == 22 then some 0 else none,responsibleOn := fun _ => .liable}
private def deliveryClause : Penalty.Clause String := {
  debtId := delivery.debtId,form := .signedDocument,agreedForThisBreach := true,tariff := {fine := 900}}
private def expense := ((downstreamFine ref "санкция покупателю" delivery deliveryClause (t 22) (t 23) (yes 23)).toOption).get (by decide)
private def gross : F := {ref,market := prices,completeThrough := t 30,heads := [
  expense,
  ⟨"временное помещение",t 22,yes 23,.actual (.localPrice "помещение" 2)⟩,
  ⟨"торговля",t 22,yes 23,.profit (yes 24) trading⟩]}
private def penalty : PenaltyAward String String := ⟨ref,rub,.offset,⟨500,500,500⟩,t 22,t 25⟩
/-- Установленные потери заказчика до зачёта санкции с подрядчика. -/
def constructionLosses := gross
private def receipt (id : String) (credit : Credit String) (n : Nat) (day := 26) : Receipt String String :=
  ⟨ref,id,rub,t day,t day,credit,n⟩
private def settled := {gross with
  penalty := some penalty
  receipts := [receipt "убытки" .paidDamages 200,receipt "пеня" .paidPenalty 100]}
private def performed (time : Moment) :=
  let done : ClaimTransfer.Entry String (DebtAssumption.Posting String String String) :=
    ⟨"работы","последние четыре",time,.external ⟨contractor,owner,"секция",4,.principal⟩⟩
  {building with performance := building.performance ++ [done]}
private def assess (f : F) (c := building) (day := 28) (known := 30) (liability := Penalty.Liability.liable) :=
  workAward c f (t day) (t known) (fun _ => liability) Prod.mk
private def amounts (f : F) (c := building) (day := 28) (known := 30) (liability := Penalty.Liability.liable) :=
  (assess f c day known liability).map (fun a => (a.actual,a.profit,a.restored,a.damages,a.penalty))
private def separate := {gross with heads := []}

example :
    amounts gross = .ok (1200,700,0,1900,0) ∧
    amounts settled = .ok (1200,700,0,1200,400) ∧
    (assess settled).map Award.damagesDuty = .ok (some ⟨contractor,owner,.perform (rub,1200)⟩) ∧
    amounts settled (performed (t 24)) = amounts settled ∧
    ((workDelay (performed (t 21 0)) ref.duty ref.episode (t 28) (t 30) (fun _ => .liable)).map
      (fun b => b.map Breach.ref)) = .ok (some ref) ∧
    amounts settled (performed (t 20 23)) = .ok (0,0,0,0,0) ∧
    amounts settled building 20 20 = .ok (0,0,0,0,0) ∧
    amounts settled building 28 30 .excused = .ok (0,0,0,0,0) ∧
    amounts settled building 28 30 .unknown = .error (.damages .liabilityEvidence) ∧
    amounts {gross with ref := {ref with debtor := building.source.leaving}} = .error (.damages .scope) := by
  repeat' first | apply And.intro | rfl

private def head (h : Harm String) : F := {separate with heads := [⟨"простой",t 22,yes 23,h⟩]}
private def gain (f : F) (income : Nat) := {f with
  infringerIncome := some ⟨t 24,yes 24,.established income (t 24)⟩}
private def estimate (amount : Option (Moment × Nat)) := head (.estimatedProfit (.judicial amount))
example :
    amounts (gain (head (.profit (yes 24) trading)) 800) = .ok (0,800,0,800,0) ∧
    amounts (gain (head (.profit (yes 24) trading)) 600) = .ok (0,700,0,700,0) ∧
    amounts (head (.profit (.decided false (t 25)) trading)) = .ok (0,0,0,0,0) ∧
    amounts (gain separate 800) building 23 30 = .ok (0,0,0,0,0) ∧
    amounts (estimate none) = .error (.damages (.estimateRequired "простой")) ∧
    amounts (estimate (some (t 27,450))) building 25 25 = .error (.damages (.estimateRequired "простой")) ∧
    amounts (estimate (some (t 27,450))) = .ok (0,450,0,450,0) ∧
    amounts {gross with heads := [⟨"простой",t 22,.pending,.estimatedProfit (.judicial none)⟩]} =
      .error (.damages (.factNeeded "простой")) ∧
    amounts {gross with heads := [⟨"простой",t 22,.decided false (t 24),.estimatedProfit (.judicial none)⟩]} =
      .ok (0,0,0,0,0) := by repeat' first | apply And.intro | rfl

example :
    amounts {gross with market := {prices with voluntary := some (t 23),filed := none}} = .ok (1140,700,0,1840,0) ∧
    amounts {gross with market := {prices with judgmentPrices := some (t 28)}} = .ok (1260,700,0,1960,0) ∧
    amounts {gross with market := {prices with special := some (.agreement,"Москва",25)}} = .ok (2700,700,0,3400,0) ∧
    amounts {gross with market := {prices with filed := none}} = .error (.damages .priceDate) ∧
    amounts {gross with market := {prices with quotes := q "помещение" site 25 180 :: prices.quotes}} =
      .error (.damages (.marketEvidence "помещение")) ∧
    amounts {settled with receipts := settled.receipts ++ settled.receipts} = amounts settled ∧
    amounts {settled with receipts := receipt "убытки" .paidDamages 250 :: settled.receipts} =
      .error (.damages (.conflictingEntry "убытки")) ∧
    amounts {settled with limit := .byLaw 800} = .ok (1200,700,0,600,400) ∧
    amounts {settled with limit := .inAdvance 0 (.decided false (t 26))} = .ok (1200,700,0,0,400) ∧
    amounts {settled with limit := .inAdvance 0 (yes 26)} = amounts settled := by
  repeat' first | apply And.intro | rfl

-- Пример Сарбаша с вещью и санкцией по последующей продаже. Физическое
-- возвращение вещи погашает лишь ту потерю, которая состояла в её отсутствии.
private def thing : Penalty.Incident String String := {
  debtId := "передача станка",debtor := "поставщик",creditor := "дилер",basis := .contract,
  breachOn := fun d => if d == 21 then some 0 else none,responsibleOn := fun _ => .liable}
private def event := ofIncident "продажа" "станок" thing (t 21)
private def seller := Ref.mk "продажа" thing.debtId "станок" thing.debtor thing.creditor (t 21)
private def sale : F := {ref := seller,market := prices,completeThrough := t 30,heads := [
  ⟨"станок",t 21,yes 22,.actual (.established 4000 (t 22))⟩,
  ⟨"неустойка дилера",t 22,yes 23,.actual (.established 900 (t 23))⟩]}
private def recovered := {sale with receipts := [⟨seller,"акт передачи",rub,t 25,t 25,.restored "станок",4000⟩]}
private def net (f : F) := (f.award event (t 29) (t 30) Prod.mk).map Award.damages
example :
    net recovered = .ok 900 ∧
    net {recovered with receipts := recovered.receipts ++ recovered.receipts} = .ok 900 ∧
    net {recovered with limit := .inAdvance 0 (.decided false (t 29))} = .ok 0 ∧
    net {recovered with limit := .inAdvance 0 (yes 29)} = .ok 900 := by
  repeat' first | apply And.intro | rfl

private def stopSale : Restraint String String String := {
  contract := "концессия",id := "запрет",duty := ⟨"пользователь","правообладатель",.refrain "продажа партии"⟩,
  start := t 1,ends := some (t 26),completeThrough := t 30,canEnjoin := yes 1}
private def row (id : String) (first last : Nat) : Conduct String String String :=
  ⟨id,stopSale.duty.debtor,"продажа партии",t first,some (t last),yes first⟩
private def franchise := {stopSale with threats := [row "закупка" 15 20],acts := [row "продажа" 20 23]}
private def injunction (r : Restraint String String String) (day : Nat) := r.injunction (t day) (t 30)
private def franchiseEvent (r : Restraint String String String) (id : String) (day : Nat) :=
  (r.breach id (t day) (t 30) .liable).map (fun e => e.map Breach.ref)
private def resale : Ref String String := ⟨franchise.contract,franchise.id,"продажа",franchise.duty.debtor,franchise.duty.creditor,t 20⟩
private def brand : F := {separate with ref := resale,heads := [
  ⟨"потеря дохода",t 21,yes 25,.estimatedProfit (.judicial (some (t 26,450)))⟩]}
private def brandLoss := do
  let event ← franchise.breach "продажа" (t 27) (t 30) .liable
  (brand.award event (t 27) (t 30) Prod.mk).map Award.damages
example :
    injunction franchise 16 = .ok (some franchise.duty) ∧
    franchiseEvent franchise "закупка" 16 = .ok none ∧
    injunction franchise 21 = .ok (some franchise.duty) ∧
    injunction franchise 24 = .ok none ∧
    franchiseEvent franchise "продажа" 27 = .ok (some resale) ∧ brandLoss = .ok 450 ∧
    injunction {franchise with canEnjoin := .decided false (t 10)} 16 = .ok none ∧
    injunction {stopSale with threats := [{row "опасение" 15 20 with established := .decided false (t 18)}]} 16 = .ok none := by
  repeat' first | apply And.intro | rfl

end Obligations.DamageExamples
