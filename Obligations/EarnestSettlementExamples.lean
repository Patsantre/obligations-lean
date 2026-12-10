import Obligations.EarnestSettlement
import Obligations.EarnestMoneyExamples

namespace Obligations.EarnestSettlementExamples
open EarnestMoney Settlement
open EarnestMoneyExamples (sale direct future promise entry)
open Surety (Moment)

private def t (d h : Nat) : Moment := ⟨d,h⟩
private def whenEnded := t 7 12
private def stopped := {sale with delivered := none}
private def file := {direct with payments := direct.payments.filter (fun x => x.2.posting == Posting.underClause)}
private def beforePerformance : Facts := {otherPerformanceStarted := some false,provedLoss := 35000}
private def failure (party : String) : Cause String := .nonperformance (some party)
private def event (why : Cause String) (id := "К") (whenAt := whenEnded) : Incident String String := ⟨id,whenAt,why⟩
private def buyer := sale.sale.buyer
private def seller := sale.sale.seller
private def check (f : File String String) (why : Cause String) (facts := beforePerformance)
    (now := t 12 18) (s := stopped) :=
  resolveSale f s (some (event why)) facts now

private inductive View where
  | live (balance : Option Nat) | signed (time : Moment) | outside (kind : Kind) | unbound (party : String)
  | pendingLoss (retained returned fine received : Nat) (why : Settlement.Issue)
  | amounts (retained price returned fine loss : Nat) (responsible : String) (late excess : Nat)
  deriving DecidableEq
private def outstanding (l : Line String) : Nat :=
  match l.due with | some ⟨_,_,.perform n⟩ => n | _ => 0
private def view : Outcome String String → View
  | .performing a => .live a.remainingPrice
  | .promiseKept _ time => .signed time
  | .closed (.outside381 k) => .outside k
  | .closed (.notBound party) => .unbound party
  | .closed (.settled a) => match a.damages.determined with
    | .error why => .pendingLoss a.retainedAsSanction (outstanding a.capital) (outstanding a.sanction)
        a.damages.received why
    | .ok loss => .amounts a.retainedAsSanction a.keptAsPrice (outstanding a.capital)
        (outstanding a.sanction) (outstanding loss) loss.debtor a.laterTransfers
        (a.capital.excess+a.sanction.excess+loss.excess)

example :
    (check file .agreement).map view = .ok (.amounts 0 0 20000 0 0 seller 0 0) ∧
    (check file .impossibility416).map view = .ok (.amounts 0 0 20000 0 0 seller 0 0) ∧
    (check file (failure buyer)).map view = .ok (.amounts 20000 0 0 0 15000 buyer 0 0) ∧
    (check file (failure seller)).map view = .ok (.amounts 0 0 20000 20000 15000 seller 0 0) ∧
    (check file (failure seller) {beforePerformance with provedLoss := 5000}).map view =
      .ok (.amounts 0 0 20000 20000 0 seller 0 0) ∧
    (check file .delay).map view = .ok (.live (some 70000)) ∧
    (check file (failure seller) beforePerformance (t 7 11)).map view = .ok (.live (some 70000)) ∧
    (check file (.nonperformance none)).map view = .error .responsibility ∧
    (check file (failure "посторонний")).map view = .error .caseMismatch ∧
    (check {file with evidence := {}} (failure seller)).map view = .ok (.outside .advance) := by
  repeat' first | apply And.intro | rfl

private def half : Measure := .factor ⟨1,2,by decide,by decide⟩
private def reduced := {beforePerformance with
  terms := {onTaker := half,onGiver := half}
  absenceOfIntent := some true,offsetBasis := some .awardedSanction}
private def court : Review := {
  decidedAt := t 12 9
  findings := {debtor := .business, motion := .reasonedFirstInstance, clearlyDisproportionate := true}
  award333 := some 12000}

example :
    let cumulative := {beforePerformance with terms := {losses := .cumulative}}
    let limited := {beforePerformance with terms := {losses := .exclusive}}
    let judicial := {beforePerformance with review := some court,offsetBasis := some .awardedSanction}
    (check file (failure seller) cumulative).map view = .ok (.amounts 0 0 20000 20000 35000 seller 0 0) ∧
    (check file (failure seller) reduced).map view = .ok (.amounts 0 0 20000 10000 25000 seller 0 0) ∧
    (check file (failure buyer) reduced).map view = .ok (.amounts 10000 0 10000 0 25000 buyer 0 0) ∧
    (check file (failure buyer) {reduced with offsetBasis := some .deposit}).map view =
      .ok (.amounts 10000 0 10000 0 15000 buyer 0 0) ∧
    (check file (failure buyer) {reduced with offsetBasis := none}).map view =
      .ok (.pendingLoss 10000 10000 0 0 .offsetBasis) ∧
    (check file (failure buyer) {reduced with absenceOfIntent := some false}).map view =
      .ok (.amounts 20000 0 0 0 15000 buyer 0 0) ∧
    (check file (failure buyer) {reduced with absenceOfIntent := none}).map view = .error .limitation ∧
    (check file (failure seller) {limited with absenceOfIntent := some false}).map view =
      .ok (.amounts 0 0 20000 20000 15000 seller 0 0) ∧
    (check file (failure buyer) judicial (t 12 8)).map view = .ok (.amounts 20000 0 0 0 15000 buyer 0 0) ∧
    (check file (failure buyer) judicial).map view = .ok (.amounts 12000 0 8000 0 23000 buyer 0 0) ∧
    (check file (failure seller) judicial).map view = .ok (.amounts 0 0 20000 12000 23000 seller 0 0) := by
  repeat' first | apply And.intro | rfl

private def wire (n : Nat) (posting : Posting) (time := t 9 10) := entry "К" seller buyer time n posting
private def paid := {file with payments := file.payments ++ [
  ("возврат",wire 7000 .refundOfEarnest),("возврат",wire 7000 .refundOfEarnest),
  ("санкция",wire 5000 (.earnestSanction whenEnded)),("убытки",wire 2000 (.damagesForNonperformance whenEnded)),
  ("иной эпизод",wire 8000 (.damagesForNonperformance (t 6 11)))]}

example :
    let later := {file with
      evidence := {finding := some (t 12 9,.earnest)}
      payments := file.payments ++ [("после прекращения",entry "К" buyer seller (t 8 9) 5000)]}
    (check paid (failure seller)).map view = .ok (.amounts 0 0 13000 15000 13000 seller 0 0) ∧
    (check paid (failure seller) {reduced with offsetBasis := none}).map view =
      .ok (.pendingLoss 0 13000 5000 2000 .offsetBasis) ∧
    (check paid (failure seller) beforePerformance (t 9 9)).map view = .ok (.amounts 0 0 20000 20000 15000 seller 0 0) ∧
    (check {file with payments := file.payments ++ [("капитал",wire 22000 .refundOfEarnest)]} (failure seller)).map view =
      .ok (.amounts 0 0 0 20000 15000 seller 0 2000) ∧
    (check {file with payments := file.payments ++ [("ранний",wire 1 .refundOfEarnest (t 6 9))]} .agreement).map view =
      .ok (.amounts 0 0 19999 0 0 seller 0 0) ∧
    (check {file with payments := file.payments ++ [("ранний",wire 1 .refundOfEarnest (t 3 9))]} .agreement).map view =
      .error .paymentPurpose ∧
    (check {paid with payments := ("возврат",wire 7001 .refundOfEarnest) :: paid.payments} .agreement).map view =
      .error (.source .record) ∧
    (check later (failure seller) beforePerformance (t 11 10)).map view = .ok (.outside .advance) ∧
    (check later (failure seller)).map view = .ok (.amounts 0 0 20000 20000 15000 seller 5000 0) := by
  repeat' first | apply And.intro | rfl

example :
    let earlier := {file with payments := file.payments ++ [("частичный возврат",wire 7000 .refundOfEarnest (t 6 9))]}
    let decreased := {beforePerformance with priorRefund := some .reducesEarnest}
    let unchanged := {beforePerformance with priorRefund := some .creditedAgainstReturn}
    (check earlier (failure seller) decreased (t 7 11)).map view = .ok (.live (some 77000)) ∧
    (check earlier (failure seller) unchanged (t 7 11)).map view = .ok (.live (some 70000)) ∧
    (check earlier .agreement).map view = .ok (.amounts 0 0 13000 0 0 seller 0 0) ∧
    (check earlier (failure seller)).map view = .error .priorRefund ∧
    (check earlier (failure seller) decreased).map view = .ok (.amounts 0 0 13000 13000 22000 seller 0 0) ∧
    (check earlier (failure seller) unchanged).map view = .ok (.amounts 0 0 13000 20000 15000 seller 0 0) ∧
    (check earlier (failure buyer) unchanged).map view = .ok (.amounts 13000 0 0 7000 15000 buyer 0 0) := by
  repeat' first | apply And.intro | rfl

example :
    let pre := promise true
    let back := entry "П" buyer seller (t 6 9) 7000 .refundOfEarnest
    let refunded := {pre with payments := ("вернули раньше",back) :: pre.payments}
    let atDate := fun time => (refunded.saleAccount future time .ordinary (some .reducesEarnest)).map fun a =>
      (a.heldForConclusion,a.remainingPrice,a.refundDue)
    let restored := {file with payments := file.payments ++ [("возврат",wire 7000 .refundOfEarnest (t 6 9))]}
    let bySchedule := (restored.saleAccount sale (t 10 15) .ordinary (some .reducesEarnest)).map fun a =>
      (a.remainingPrice,a.installments.map (·.due))
    atDate (t 7 9) = .ok (13000,none,none) ∧
    atDate (t 8 9) = .ok (0,some 90000,Money.paymentDuty buyer seller id 13000) ∧
    bySchedule = .ok (some 77000,some 17000) := by repeat' first | apply And.intro | rfl

-- При известной частичной оплате судьбу конкретных 20 000 выясняют
-- по расчёту прекращения. Оставшиеся в цене 8 000 повторно не возвращаются.
example :
    let additional := {file with payments := file.payments ++ [
      ("отдельная часть цены",entry "К" buyer seller (t 6 10) 3000 .ordinaryPrice)]}
    let apportioned := {beforePerformance with division := some ⟨8000,12000⟩}
    (check additional .agreement).map view = .error .division ∧
    (check additional .agreement apportioned).map view = .ok (.amounts 0 8000 12000 0 0 seller 0 0) ∧
    (check additional (failure seller) apportioned).map view =
      .ok (.amounts 0 8000 12000 12000 23000 seller 0 0) ∧
    (check additional .agreement {apportioned with division := some ⟨9000,12000⟩}).map view = .error .division ∧
    (check file .agreement {beforePerformance with otherPerformanceStarted := none}).map view = .error .started ∧
    (check file (failure seller) beforePerformance (t 12 18) sale).map view = .error .chronology := by
  repeat' first | apply And.intro | rfl

example :
    let pre := promise true
    let unformed := {future with formed := none,delivered := none}
    let read := fun f s id party time =>
      (resolveSale f s (some (event (failure party) id time)) {provedLoss := 35000} (t 12 18)).map view
    read pre unformed "П" buyer whenEnded = .ok (.amounts 0 0 20000 20000 15000 buyer 0 0) ∧
    read pre unformed "П" seller whenEnded = .ok (.amounts 20000 0 0 0 15000 seller 0 0) ∧
    read {pre with preliminaryPromisors := .takerOnly} unformed "П" seller whenEnded = .ok (.unbound seller) ∧
    read pre future "П" buyer (t 9 9) = .ok (.signed (t 8 9)) ∧
    read pre future "К" seller (t 9 9) = .ok (.signed (t 8 9)) ∧
    read pre future "П" buyer whenEnded = .error .chronology := by repeat' first | apply And.intro | rfl

example :
    let service : File String String := {
      contract := "услуга",giver := "заказчик",taker := "исполнитель"
      cash := "RUB",purpose := .price,evidence := {writing := some (t 1 9,.earnest)}
      payments := [("взнос",entry "услуга" "заказчик" "исполнитель" (t 2 10) 6000)]}
    let e := event (failure "исполнитель") "услуга" (t 4 9)
    let inspect := fun doneAt => (closeContract service e {otherPerformanceStarted := some false,provedLoss := 9000}
      (t 6 9) doneAt).map fun a => match a with
        | some (.settled result) => (result.capital.due,result.sanction.due,result.damages.determined.toOption.bind (·.due))
        | _ => (none,none,none)
    let owes := Money.paymentDuty "исполнитель" "заказчик" id
    inspect none = .ok (owes 6000,owes 6000,owes 3000) ∧
    inspect (some (t 3 18)) = .ok (none,none,none) := by exact ⟨rfl,rfl⟩

end Obligations.EarnestSettlementExamples
