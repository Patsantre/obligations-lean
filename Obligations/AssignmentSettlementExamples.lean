import Obligations.AssignmentSettlement

namespace Obligations.AssignmentSettlementExamples
open ClaimTransfer ClaimTransfer.Bargain
open Surety (Moment)
private abbrev B := Book String String String
private abbrev C := Contract String String String
private def t (day : Nat) (hour := 18) : Moment := ⟨day,hour⟩
private def old := "продавец требования"
private def fund := "покупатель требования"
private def buyer := "должник по цене автомобиля"
private def rub := "RUB"
private def sale : Sale String String := ⟨old,buyer,"автомобиль",10000⟩
private def right := Future.Right.salePrice sale "продажа А" "цена А" rub (t 2 9) {maturity := .fixed ⟨20,20,by decide⟩}
private def second := Future.Right.salePrice {sale with price := 6000} "продажа Б" "цена Б" rub (t 9) right.exercise
private def c : C := {
  id := "У",version := "ред. 1",document := "условия",assignor := old,assignee := fund,
  description := {selection := .each,category := some sale.item},basis := .sale rub (.fixed 7000),
  closing := .onFullPrice,considerationDue := some (t 6)}
private def signature (who : String) (time : Moment) (doc := c.document) (purpose : Purpose String := .contract) :
    Declaration String String := ⟨c.id,c.version,doc,purpose,who,if who == old then fund else old,time⟩
private def signs := [signature old (t 3 9),signature fund (t 4 10)]
private def instalment (id : String) (time : Moment) (n : Nat) : Entry String (PriceReceipt String String String) :=
  ⟨c.id,id,time,⟨c.version,fund,old,rub,n,false⟩⟩
private def consideration := [instalment "П1" (t 5 9) 3000,instalment "П2" (t 7 10) 4000]
private def payment (id : String) (time : Moment) (toParty : String) (amount : Nat) :=
  Entry.mk right.claim.id id time (Posting.pay (Key := String) ⟨buyer,toParty,rub,amount,false⟩)
private def forward (id original : String) (time : Moment) (amount : Nat) :=
  Entry.mk right.claim.id id time (Posting.forward original ⟨old,fund,rub,amount,false⟩)
private def letter : Notice String String := {
  deal := c.id,right := right.claim.id,sender := old,addressedTo := buyer,namedCreditor := fund,identifiesScope := true,
  form := .signedPaper,sent := t 8,delivery := .received (t 9 9)}
private def wires := [payment "ранний" (t 6) old 1000,payment "при переходе" (t 7 10) fund 1000,
  payment "до письма" (t 8) old 2000,payment "после письма" (t 9 12) old 1500,
  forward "пересылка 1" "до письма" (t 10) 800,forward "пересылка 2" "после письма" (t 11) 1000,
  payment "новому" (t 12) fund 1000]
private def attributed (n day : Nat) : Attribution String String :=
  ⟨c.id,right.claim.id,"после письма",old,fund,n,t day⟩
private def b : B := {
  contract := c,facts := {completeThrough := t 25,declarations := signs,payments := consideration},rights := [right],
  history := {register := ⟨t 25,[],[]⟩,notices := [letter],payments := wires},evidence := [attributed 1500 12]}
private def view (book : B) (cut asOf : Moment) (id := right.claim.id) :
    Except Problem (Future.Stage × Nat × Nat × Nat × Nat × Nat) := do
  let s ← book.atTime cut asOf
  let some p := s.positions.find? (fun r => r.right == id) | throw (.future .differentSource)
  return (p.stage,p.original,p.assigned,p.elsewhere,p.discharged,p.actuallyReceived)
private def balances (book : B) (day : Nat) (known := 20) :
    Except Problem (Nat × Nat × Option Nat × Turnover) := do
  let s ← book.atTime (t day) (t known)
  let some p := s.positions.head? | throw (.future .differentSource)
  let received ← p.collected
  return (p.original,p.assigned,s.consideration.bind Consideration.balance,received)
private def priceDuty (book : B) (day : Nat) (dueOnly := false) :=
  book.priceDuty (t day) (t day) (fun _ n => n) dueOnly
private def transmit (book : B) (day asOf : Nat) :=
  book.forwardDuty right.claim.id (t day) (t asOf) (fun _ n => n)
private def change (book : B) (terms : C) : B := {book with contract := terms}

example :
    view b (t 3) (t 3) = .ok (.beforeAgreement,10000,0,0,0,0) ∧
    priceDuty b 3 = .ok none ∧ priceDuty b 4 = .ok (some ⟨fund,old,.perform 7000⟩) ∧
    priceDuty b 5 true = .ok none ∧ priceDuty b 6 true = .ok (some ⟨fund,old,.perform 4000⟩) ∧
    priceDuty b 7 = .ok none ∧
    view b (t 6) (t 6) = .ok (.awaitingTransfer,9000,0,0,1000,0) ∧
    view b (t 7 9) (t 7) = .ok (.awaitingTransfer,9000,0,0,1000,0) ∧
    view b (t 7 10) (t 7) = .ok (.identified .existing (t 7 10),0,8000,0,2000,1000) ∧
    balances b 8 = .ok (0,6000,some 0,⟨2000,2000,0⟩) ∧
    balances b 9 9 = .ok (0,6000,some 0,⟨2000,3500,0⟩) ∧
    balances b 9 12 = .ok (0,6000,some 0,⟨3500,3500,0⟩) ∧
    balances b 10 = .ok (0,6000,some 0,⟨2700,2700,800⟩) ∧
    balances b 11 = .ok (0,5000,some 0,⟨1700,1700,1800⟩) ∧
    view b (t 12) (t 12) = .ok (.identified .existing (t 7 10),0,4000,0,6000,3800) ∧
    transmit b 9 9 = .error .classification ∧ transmit b 11 12 = .ok (some ⟨old,fund,.perform 1700⟩) := by
  repeat' first | apply And.intro | rfl

private def disputedReceipt := {b with evidence := [],history := {b.history with payments := [
  payment "после письма" (t 9 12) old 1500,
  forward "перевод 500" "после письма" (t 10) 500,
  forward "перевод 1000" "после письма" (t 11) 1000]}}

theorem disputed_receipt_forwarded :
    balances disputedReceipt 9 = .ok (0,10000,some 0,⟨0,1500,0⟩) ∧
    balances disputedReceipt 10 = .ok (0,9500,some 0,⟨0,1000,500⟩) ∧
    balances disputedReceipt 11 = .ok (0,8500,some 0,⟨0,0,1500⟩) ∧
    transmit disputedReceipt 10 20 = .error .classification ∧
    transmit disputedReceipt 11 20 = .ok none ∧
    transmit {disputedReceipt with evidence := [attributed 500 9,attributed 1500 10]} 11 20 =
      .error .receiptEvidence := by
  repeat' first | apply And.intro | rfl

private def twoReceipts := {b with evidence := [],history := {b.history with payments := [
  payment "до письма" (t 8) old 2000, payment "после письма" (t 9 12) old 1500,
  forward "перевод" "после письма" (t 10) 1500]}}

theorem forwarding_disputed_preserves_other_receipt :
    balances twoReceipts 9 = .ok (0,8000,some 0,⟨2000,3500,0⟩) ∧
    balances twoReceipts 10 = .ok (0,6500,some 0,⟨2000,2000,1500⟩) ∧
    transmit twoReceipts 10 20 = .ok (some ⟨old,fund,.perform 2000⟩) := by
  repeat' first | apply And.intro | rfl

/-- Журнал платежей закрыт на десятый день. Меняется только дата сведений
о второй записи, которая к этому моменту уже полностью переслана. -/
theorem later_reports_on_closed_receipts :
    let book := {twoReceipts with evidence := [attributed 500 11, attributed 1500 12]}
    transmit book 10 10 = .ok (some ⟨old,fund,.perform 2000⟩) ∧
    transmit book 10 11 = .ok (some ⟨old,fund,.perform 2000⟩) ∧
    transmit book 10 12 = .error .receiptEvidence ∧
    transmit book 10 20 = .error .receiptEvidence := by
  repeat' first | apply And.intro | rfl

private def ordinary := {c with closing := .underContract .onAvailability}
private def usual : C := {ordinary with basis := .sale rub .usual}
private def quote (amount : Nat) : Comparable String String := ⟨c.id,c.version,rub,amount,true,t 9⟩
private def withPrices (terms : C) (prices : List (Comparable String String)) : B :=
  {b with contract := terms,facts := {b.facts with prices}}
private def signOnly (ds : List (Declaration String String)) : B := {b with facts := {b.facts with declarations := ds}}
example :
    view (change b ordinary) (t 4 10) (t 4) = .ok (.identified .existing (t 4 10),0,10000,0,0,0) ∧
    view (signOnly [signature old (t 3),{(signature fund (t 4)) with version := "ред. 2"}]) (t 6) (t 6) =
      .ok (.beforeAgreement,9000,0,0,1000,0) ∧
    priceDuty (change b usual) 7 = .error .priceEvidence ∧
    view (change b usual) (t 4 10) (t 4) = .ok (.identified .existing (t 4 10),0,10000,0,0,0) ∧
    priceDuty (withPrices usual [quote 7800]) 9 = .ok (some ⟨fund,old,.perform 800⟩) ∧
    priceDuty (withPrices usual [quote 7800,quote 8100]) 9 = .error .priceEvidence ∧
    priceDuty (withPrices usual [{(quote 7800) with comparable := false}]) 9 = .error .priceEvidence ∧
    view (withPrices {usual with closing := .onFullPrice} [quote 7000]) (t 7) (t 9) =
      .ok (.identified .existing (t 7 10),0,8000,0,2000,1000) ∧
    view (change b {c with statute := some ("специальный закон",some (.notBefore (t 5)))}) (t 5) (t 5) =
      .ok (.identified .existing (t 5),0,10000,0,0,0) := by repeat' first | apply And.intro | rfl

private def splitAct := {c with closing := .separateAct "акт"}
private def signAct (who : String) (day : Nat) := signature who (t day) "акт" (.convey right.claim.id)
private def signedAct (extra : List (Declaration String String)) := change (signOnly (signs++extra)) splitAct
private def court : Judgment String String := ⟨c.id,c.version,right.claim.id,"акт",fund,old,t 10,t 12⟩
private def byCourt := {b with contract := splitAct,facts := {b.facts with judgments := [court]}}
private def quiet (book : B) := {book with history := {book.history with payments := [],notices := []}}
private def method (book : B) (day asOf : Nat) :=
  (book.atTime (t day) (t asOf)).map (fun s => (s.positions.head?.bind Position.instrument,s.positions.head?.bind Position.finding))
example :
    method (quiet (signedAct [signAct old 6])) 7 7 = .ok (some .waitingForAct,some .noEvent) ∧
    method (quiet (signedAct [signAct old 6,{(signAct fund 7) with document := "другой акт"}])) 7 7 =
      .ok (some .waitingForAct,some .noEvent) ∧
    view (quiet (signedAct [signAct old 6,signAct fund 7])) (t 7) (t 7) =
      .ok (.identified .existing (t 7),0,10000,0,0,0) ∧
    method (quiet byCourt) 10 10 = .ok (some .waitingForAct,some .noEvent) ∧
    method (quiet byCourt) 10 12 = .ok (some .court,some .passed) ∧
    method (quiet {byCourt with facts := {byCourt.facts with judgments := [{court with claimant := buyer}]}}) 10 12 =
      .ok (some .waitingForAct,some .noEvent) := by repeat' first | apply And.intro | rfl

private def commission (base : Basis String) (distribution : CollectionRule) : B :=
  {b with contract := {ordinary with basis := base,collections := distribution},facts := {b.facts with payments := []}}
private def quarter : CollectionRule := .fraction 1 4 (by decide) (by decide)
example :
    balances (change b {c with collections := .deduct 300}) 11 = .ok (0,5000,some 0,⟨1100,1100,1800⟩) ∧
    balances (change b {c with collections := .retain}) 11 = .ok (0,5000,some 0,⟨0,0,1800⟩) ∧
    transmit {b with evidence := [attributed 1501 9]} 9 9 = .error .receiptEvidence ∧
    transmit {b with evidence := [attributed 0 9]} 9 9 = .ok (some ⟨old,fund,.perform 2000⟩) ∧
    priceDuty (commission (.proceeds rub quarter) .all) 8 = .ok (some ⟨fund,old,.perform 250⟩) ∧
    priceDuty (commission (.proceeds rub quarter) .all) 12 = .ok (some ⟨fund,old,.perform 950⟩) ∧
    priceDuty (commission .gift .all) 12 = .ok none ∧
    priceDuty (commission (.exchange "пшеница, кг" 100) .all) 12 = .ok (some ⟨fund,old,.perform 100⟩) := by
  repeat' first | apply And.intro | rfl

private def portfolio := {b with rights := [right,second]}
private def portfolioReceipts : B :=
  let priced := commission (.proceeds rub quarter) .all
  let extra := {(payment "по Б" (t 12 10) fund 2000) with right := second.claim.id}
  {priced with rights := [right,second],history := {priced.history with payments := extra :: wires}}
example :
    priceDuty portfolio 5 = .ok (some ⟨fund,old,.perform 4000⟩) ∧
    view portfolio (t 7) (t 7) second.claim.id = .ok (.notArisen,0,0,0,0,0) ∧
    view portfolio (t 9) (t 9) second.claim.id = .ok (.identified .futureAtOrigin (t 9),0,6000,0,0,0) ∧
    priceDuty portfolioReceipts 12 = .ok (some ⟨fund,old,.perform 1450⟩) ∧
    priceDuty {b with facts := {b.facts with payments := consideration++consideration.reverse}} 6 =
      .ok (some ⟨fund,old,.perform 4000⟩) ∧
    priceDuty {b with facts := {b.facts with payments := [instalment "П" (t 5) 2,instalment "П" (t 6) 3]}} 6 =
      .error (.core .conflict) := by repeat' first | apply And.intro | rfl

private def notarizedSource (signed : Moment) : Formality.FileFacts String String := {
  source := right.contract,originalForm := some .notarial,agreed := signed,
  completeThrough := t 25,formSettledOn := some signed}
private def invalidGround : B := {
  b with contract := ordinary,groundForm := some ⟨right.claim.id,notarizedSource (t 4 10)⟩,
         history := {b.history with payments := [payment "по письму" (t 10) fund 1200]}}
private def invalidDeed : B :=
  let book := quiet (signedAct [signAct old 6,signAct fund 7])
  {book with actForm := fun _ => some (notarizedSource (t 7)),
             facts := {book.facts with payments := [instalment "первый взнос" (t 5) 3000]}}
example :
    method invalidGround 10 10 = .ok (some .contract,some (.defectiveForm .invalid)) ∧
    priceDuty invalidGround 6 = .ok none ∧
    view invalidGround (t 10) (t 10) = .ok (.identified .existing (t 4 10),8800,0,0,1200,0) ∧
    method invalidDeed 8 8 = .ok (some .bilateralAct,some (.defectiveForm .invalid)) ∧
    priceDuty invalidDeed 8 = .ok (some ⟨fund,old,.perform 4000⟩) ∧
    method {invalidDeed with groundForm := invalidGround.groundForm} 8 8 = .error (.form .specialLaw) ∧
    method (quiet {b with contract := ordinary,limits := fun _ => {terms := {assignmentForbidden := true}}}) 5 5 =
      .ok (some .contract,some .lawProhibits) := by repeat' first | apply And.intro | rfl

private def middle := "торговый дом"
private def acquired : File String String String := {
  claim := right.claim,opening := right.available,opensBeforeEntries := true,completeThrough := t 25,
  proposal := {id := "первая уступка",move := ⟨right.claim.id,buyer,old,middle,t 6 9⟩,route := .agreement true true}}
private def middleTerms := {ordinary with assignor := middle}
private def downstream : B := {
  contract := middleTerms,rights := [right],upstream := fun _ => some acquired,
  facts := {completeThrough := t 25,declarations := [
    {(signature old (t 3 9)) with byParty := middle},{(signature fund (t 4 10)) with toParty := middle}]},
  history := {
    register := b.history.register,notices := [
    {letter with deal := acquired.proposal.id,namedCreditor := middle,sent := t 6 9,delivery := .received (t 7)},
    {letter with sender := middle,sent := t 8,delivery := .received (t 9)}],
    payments := [payment "торговому дому" (t 8) middle 2000,
      ⟨right.claim.id,"перечислено",t 10,.forward "торговому дому" ⟨middle,fund,rub,800,false⟩⟩]}}
example :
    view downstream (t 5) (t 5) = .ok (.notAcquired,0,0,10000,0,0) ∧
    view downstream (t 6 9) (t 6) = .ok (.identified .futureAcquisition (t 6 9),0,10000,0,0,0) ∧
    view downstream (t 8) (t 8) = .ok (.identified .futureAcquisition (t 6 9),0,8000,0,2000,0) ∧
    transmit downstream 8 8 = .ok (some ⟨middle,fund,.perform 2000⟩) ∧
    view downstream (t 10) (t 10) = .ok (.identified .futureAcquisition (t 6 9),0,8000,0,2000,800) ∧
    transmit downstream 10 10 = .ok (some ⟨middle,fund,.perform 1200⟩) := by repeat' first | apply And.intro | rfl

private def prepaid (credited : Bool) : B :=
  let wire := instalment "аванс" (t 2) 7500
  {b with facts := {b.facts with payments := [{wire with event := {wire.event with advanceApplied := credited}}]}}
private def unknownPrice : B := change (quiet b) {usual with closing := .onFullPrice}
example :
    method (prepaid false) 5 5 = .ok (some .waitingForPrice,some .noEvent) ∧
    method (prepaid true) 4 4 = .ok (some .paidPrice,some .passed) ∧
    ((prepaid true).atTime (t 4) (t 4)).map (fun s => s.consideration.bind Consideration.excess) = .ok (some 500) ∧
    view unknownPrice (t 6) (t 6) = .error .priceEvidence ∧
    view {unknownPrice with rights := [second]} (t 6) (t 6) second.claim.id = .ok (.notArisen,0,0,0,0,0) ∧
    view (change unknownPrice {unknownPrice.contract with description := {selection := .named "иная цена"}}) (t 6) (t 6) =
      .ok (.outsideDescription,10000,0,0,0,0) ∧
    method (quiet (signedAct [signAct old 6,{(signAct fund 7) with purpose := .convey second.claim.id}])) 7 7 =
      .ok (some .waitingForAct,some .noEvent) := by repeat' first | apply And.intro | rfl

/-- Исходные факты продажи автомобиля для продолжения казуса в § 11. -/
def automobile : Book String String String := b

end Obligations.AssignmentSettlementExamples
