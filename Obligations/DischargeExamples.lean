import Obligations.PerformanceDocuments
import Obligations.DelayMoney
import Obligations.SaleLifecycle

namespace Obligations.DischargeExamples
open Discharge
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
private def t (d : Nat) (order := 0) : Moment := ⟨d,order⟩
private def yes := Evidence.decided true (t 1)
private def no := Evidence.decided false (t 1)
private def sale : Sale String String := ⟨"поставщик","покупатель","станок № 8",120000⟩
private def deed := "продажа станка"
private def wireDebt : Security.Installments String String :=
  ⟨"цена",sale.buyer,sale.seller,1,sale.price,[⟨10,sale.price⟩],by decide,[⟨15,30000⟩]⟩
private def price : Duty String String := ⟨{schedule := Delay.Schedule.ofInstallments deed "просрочка цены" wireDebt 11 (t 40)},true⟩
private def delivery : Duty String String := ⟨{
  schedule := Delay.Schedule.ofDatedDuty deed "передача" "просрочка передачи" ⟨sale.delivery,10,.pending⟩ (t 1) (t 40)},false⟩
private def pay := price.target
private def give := delivery.target
private def emptyBook : Book String String := {duties := [delivery,price]}
private def terms : Pact String String := {
  id := "соглашение сторон",left := sale.seller,right := sale.buyer,effective := t 12,leftAssented := yes,rightAssented := yes,
  lawful := yes,consistentWithNature := yes,legs := [⟨give,.whole,none⟩,⟨pay,.part ⟨0,40000⟩,none⟩]}
private def agreement (p := terms) := {emptyBook with pacts := [p]}
private def balances (b : Book String String) (d : Nat) := do
  return (← b.remaining give (t d 24) (t 30), ← b.remaining pay (t d 24) (t 30))
private def result : Consequence String String String :=
  ⟨terms.id,t 18,yes,yes,⟨sale.buyer,sale.seller,.perform "вернуть полученные чертежи"⟩⟩
private def rates : Damages.DefaultInterest.Rates String := {
  depositsFrom := 1,keyFrom := 2,ruble := "рубль",year := fun _ => .common,
  deposits := fun _ _ _ => none,keyRate := fun _ => some 3650}
private def account := Damages.DefaultInterest.ofInstallments deed "просрочка цены" "рубль" "ЦФО" wireDebt 11 (t 40) rates (fun _ => .liable)
private def interest (b : Book String String) := do
  let c ← (b.history pay (t 16 24) (t 30)).mapError Damages.DefaultInterest.Issue.damages
  let a ← c.bindAccount account
  return (← a.accrued (t 16 24) (t 30)).amount

example :
    balances (agreement terms) 11 = .ok (1,120000) ∧ balances (agreement terms) 12 = .ok (0,80000) ∧
    balances (agreement terms) 15 = .ok (0,50000) ∧
    (agreement terms).remaining pay (t 16) (t 30) (.part ⟨40000,70000⟩) = .ok 0 ∧
    balances {emptyBook with pacts := [terms,terms]} 15 = .ok (0,50000) ∧
    balances (agreement {terms with rightAssented := no}) 15 = .ok (1,90000) ∧
    balances (agreement {terms with lawful := no}) 15 = .ok (1,90000) ∧
    balances (agreement {terms with consistentWithNature := no}) 15 = .ok (1,90000) ∧
    (agreement terms).consequence result (t 17) (t 30) = .ok none ∧
    (agreement terms).consequence result (t 18) (t 30) = .ok (some result.duty) ∧
    (agreement terms).consequence {result with permissible := no} (t 18) (t 30) = .ok none ∧
    interest emptyBook = .ok 690 ∧ interest (agreement terms) = .ok 490 := by
  repeat' first | apply And.intro | rfl

private def splitThing := {terms with legs := [⟨give,.part ⟨0,0⟩,none⟩,⟨pay,.whole,none⟩]}
private def legal (g : Ground String String) : Record String String := ⟨give,"основание",t 13,.whole,yes,g⟩
private def under (x : Record String String) := {emptyBook with records := [x]}
private def right : UnilateralExercise.Agreement String String := {
  reference := deed,actor := sale.buyer,addressee := sale.seller,business := .both,
  grant := fun _ => {clause := true,noticeDays := 2}}
private def noticeBook (delivered : UnilateralExercise.Delivery) (act := "выход") :=
  {emptyBook with records := (noticeRecord right ⟨act,delivered,true,false⟩ "выход" give "заявление" "п. 6 договора" .whole).toList}

example :
    (agreement splitThing).remaining pay (t 15) (t 30) = .error .scope ∧
    balances (under (legal (.event (.legalAct "акт") yes))) 13 = .ok (0,120000) ∧
    balances (under (legal (.unilateral (.legalAct "акт") sale.buyer sale.seller yes yes))) 13 = .ok (1,120000) ∧
    balances (under (legal (.unilateral (.code "прямое право") sale.seller sale.buyer yes yes))) 13 = .ok (0,120000) ∧
    balances (under (legal (.unilateral (.statute "закон") "чужой" sale.buyer yes yes))) 13 = .ok (1,120000) ∧
    balances (noticeBook (.deemedDelivered 11)) 12 = .ok (1,120000) ∧
    balances (noticeBook (.deemedDelivered 11)) 13 = .ok (0,120000) ∧
    balances (noticeBook .undelivered) 13 = .ok (1,120000) ∧
    balances (noticeBook (.received 11) "пересмотр цены") 13 = .ok (1,120000) := by
  repeat' first | apply And.intro | rfl

private def updateOpening (states : List Evidence) :=
  let event : Delay.EndOfPerformance String String :=
    ⟨delivery.case.schedule.ref,"основание",t 13,⟨0,1⟩,.otherDischarge,.pending⟩
  let source := {delivery with case := {delivery.case with
    ends := states.map (fun state => {event with established := state})}}
  let row := legal (.event (.legalAct "акт") yes)
  let b : Book String String := {duties := [source],records := [row]}
  b.remaining give (t 13) (t 30)

/-- Одно обновление не может стереть опровержение того же события
из исходной истории из-за порядка исходных записей. -/
theorem conflicting_opening_order (pendingFirst : Bool) :
    updateOpening (if pendingFirst then [.pending,no] else [no,.pending]) =
      .error (.conflictingEntry "основание") := by
  cases pendingFirst <;> rfl

example : updateOpening [.pending,.pending] = .ok 0 ∧ updateOpening [yes,yes] = .ok 0 ∧
    updateOpening [no,no] = .error (.conflictingEntry "основание") := by
  exact ⟨rfl,rfl,rfl⟩

-- Запоздалое исполнение и убытки рассчитываются из одной истории передачи.
private def late : Record String String := ⟨give,"передача станка",t 13,.whole,yes,.performance no yes⟩
private def accepted := under late
private def sellerFault : Responsibility.Case String String := ⟨delivery.case.schedule.ref,fun _ =>
  {wrongful := yes,inBusiness := no,grade := some (t 13,.ordinaryNegligence)},some (t 23)⟩
private def rental : Damages.File String String := {
  ref := delivery.case.schedule.ref,market := {place := "Тула",currency := "рубль"},completeThrough := t 40,
  heads := [⟨"аренда замены",t 12,yes,.actual (.established 900 (t 16))⟩],
  receipts := [⟨delivery.case.schedule.ref,"частичное возмещение","рубль",t 20,t 20,.paidDamages,300⟩]}
private def compensation (b : Book String String) := do
  let c ← b.history give (t 25) (t 30)
  let link : Delay.Link String := ⟨.head "аренда замены",c.whole,.delay (t 11),yes⟩
  return (← c.debtorAward sellerFault rental [link] (t 25) (t 30) Prod.mk).damages
example :
    balances accepted 12 = .ok (1,120000) ∧ balances accepted 13 = .ok (0,120000) ∧ compensation accepted = .ok 600 ∧
    balances (under {late with ground := .performance no no}) 13 = .ok (1,120000) ∧
    balances (under {late with happened := no}) 13 = .ok (1,120000) ∧
    compensation (agreement {terms with effective := t 9}) = .ok 0 := by
  repeat' first | apply And.intro | rfl

private def disputedPayment : Record String String := ⟨pay,"передача наличных",t 8,.part ⟨0,40000⟩,.pending,.performance yes yes⟩
private def receipt : Proof String String := ⟨pay,disputedPayment.id,"расписка покупателю",.receipt,t 8,t 10,⟨0,40000⟩,.decided true (t 12)⟩
private def receipted := {emptyBook with records := [disputedPayment],proofs := [receipt,receipt]}
private def transfer : BankPayment.Wire String String := ⟨"банк А","банк Б","Тула",some 9,some 11⟩
private def bankSale (w : BankPayment.Wire String String) := {emptyBook with
  records := (wireRecord w sale deed wireDebt.id "платёж 40 тыс." 0 40000 7 yes).toList}
example :
    receipted.remaining pay (t 8) (t 11) = .error (.factNeeded disputedPayment.id) ∧
    receipted.remaining pay (t 8) (t 12) = .ok 80000 ∧ receipted.remaining pay (t 16) (t 30) = .ok 50000 ∧
    (bankSale transfer).remaining pay (t 9 6) (t 30) = .ok 120000 ∧
    (bankSale transfer).remaining pay (t 9 7) (t 30) = .ok 80000 ∧
    (bankSale {transfer with payerBank := transfer.creditorBank}).remaining pay (t 10) (t 30) = .ok 120000 ∧
    (bankSale {transfer with creditedToCreditorBank := none}).remaining pay (t 10) (t 30) = .ok 120000 ∧
    (under {disputedPayment with when := t 15 24}).remaining pay (t 16) (t 30) = .error (.conflictingEntry disputedPayment.id) := by
  repeat' first | apply And.intro | rfl

private def original : Instrument String String := ⟨pay,"долговая расписка",sale.buyer,sale.seller,t 2,.whole,yes⟩
private def custody : Custody String String := ⟨original,sale.buyer,t 17,yes⟩
private def contrary (e : Evidence) : Rebuttal String String := ⟨pay,original.id,t 17,⟨90000,120000⟩,e⟩
private def assessed (obs : List (Custody String String)) (rebuttal : List (Rebuttal String String)) (day := 18) (seen := 30) := do
  let a ← emptyBook.assess pay obs rebuttal (t day) (t seen)
  return (a.upper.recordedBalance,a.upper.presumedExtinguished,a.upper.unexcluded,a.upper.contested)
example :
    assessed [custody] [] 16 = .ok (90000,0,90000,0) ∧
    assessed [custody,custody] [] = .ok (90000,90000,0,0) ∧
    assessed [custody] [contrary yes] = .ok (90000,60000,30000,0) ∧
    assessed [custody] [contrary (.decided true (t 25))] 18 20 = .ok (90000,90000,0,30000) ∧
    assessed [{custody with possessesOriginal := no}] [] = .ok (90000,0,90000,0) ∧
    assessed [{custody with holder := sale.seller}] [] = .ok (90000,0,90000,0) ∧
    assessed [{custody with doc := {original with givenTo := "посторонний"}}] [] = .ok (90000,0,90000,0) := by
  repeat' first | apply And.intro | rfl

-- Расписка уже подтвердила 40000, ещё 30000 проведены по журналу.
-- Повтор одного оригинала затрагивает только оставшиеся 50000.
private def afterReceipt (obs : List (Custody String String)) := do
  let a ← receipted.assess pay obs [] (t 18) (t 30)
  return (a.upper.recordedBalance,a.upper.presumedExtinguished,a.upper.unexcluded)

example : afterReceipt [] = .ok (50000,0,50000) ∧
    afterReceipt [custody] = .ok (50000,50000,0) ∧
    afterReceipt [custody,custody] = afterReceipt [custody] := by
  exact ⟨rfl,rfl,rfl⟩

private def unclear (obs : List (Custody String String)) := do
  let a ← (under disputedPayment).assess pay obs [] (t 18) (t 30)
  return (a.lower.recordedBalance,a.upper.recordedBalance,a.unexcluded.exact)
example : unclear [] = .ok (50000,90000,none) ∧ unclear [custody] = .ok (50000,90000,some 0) := by
  exact ⟨rfl,rfl⟩

private def acceptedMoney : Record String String := ⟨pay,"получено",t 11,.whole,yes,.performance yes yes⟩
private def exchange : Exchange String String := {
  target := pay,receiptBarrier := "отказ в расписке",instrumentBarrier := "отказ вернуть оригинал",when := t 11,
  extent := .whole,properTender := yes,accepted := .offered,requestedReceipt := yes,receipt := .refused (t 11),
  doc := some original,returnPossible := yes,returned := .refused (t 11),endorsement := no,prevents := yes}
private def papers (x : Exchange String String) (day : Nat) (b := emptyBook) := do
  let out ← x.apply b (t day) (t 30)
  let p ← out.history.position out.history.whole (t day) (t 30)
  return (out.duties,p.creditorDefault.exact,p.debtorDelay.exact)
private def lost := {exchange with
  accepted := .operation acceptedMoney.id,requestedReceipt := no,returnPossible := no,noteInReceipt := .refused (t 11)}
private def remedied := {exchange with
  receiptCured := some (t 13,.decided true (t 13)),instrumentCured := some (t 15,.decided true (t 15))}
private def noDuties := PaperDuties.mk (some false) (some false) (some false)
example :
    papers exchange 12 = .ok (noDuties,some 120000,some 0) ∧
    papers {exchange with properTender := no} 12 = .ok (noDuties,some 0,some 120000) ∧
    papers {exchange with accepted := .operation acceptedMoney.id} 12 (under acceptedMoney) =
      .ok (⟨some true,some true,some false⟩,some 0,some 0) ∧
    papers remedied 14 = .ok (noDuties,some 120000,some 0) ∧
    papers remedied 15 = .ok (noDuties,some 0,some 120000) ∧
    papers lost 12 (under acceptedMoney) = .ok (⟨some true,some false,some true⟩,some 0,some 0) ∧
    papers {lost with instrumentCured := some (t 13,yes)} 14 (under acceptedMoney) = .ok (noDuties,some 0,some 0) ∧
    papers {exchange with accepted := .operation acceptedMoney.id,returned := .given (t 11),endorsement := yes}
      12 (under acceptedMoney) = .ok (noDuties,some 0,some 0) ∧
    papers {exchange with accepted := .scheduledPayment,when := t 15 24,extent := .part ⟨0,30000⟩,doc := none} 16 =
      .ok (⟨some true,some false,some false⟩,some 0,some 90000) := by repeat' first | apply And.intro | rfl

-- Три арендных периода. Соглашение называет первый и третий.
private def rent : Security.Installments String String :=
  ⟨"плата","наниматель","наймодатель",1,120000,[⟨4,40000⟩,⟨8,40000⟩,⟨12,40000⟩],by decide,[⟨15,30000⟩]⟩
private def rentDuty : Duty String String :=
  ⟨{schedule := Delay.Schedule.ofInstallments "наём" "задержка платы" rent 5 (t 40)},true⟩
private def months : Pact String String := {terms with
  left := rent.creditor,right := rent.debtor,
  legs := [⟨rentDuty.target,.part ⟨0,40000⟩,some "первый период"⟩,
           ⟨rentDuty.target,.part ⟨80000,120000⟩,some "третий период"⟩]}
private def lease : Book String String := {duties := [rentDuty],pacts := [months]}
private def atPayment (order : Nat) :=
  (agreement {terms with effective := t 15 order}).remaining pay (t 16) (t 30)
example :
    lease.remaining rentDuty.target (t 14) (t 30) = .ok 40000 ∧
    lease.remaining rentDuty.target (t 16) (t 30) = .ok 10000 ∧
    lease.remaining rentDuty.target (t 16) (t 30) (.part ⟨70000,80000⟩) = .ok 10000 ∧
    atPayment 23 = .ok 50000 ∧ atPayment 24 = .error .chronology ∧ atPayment 25 = .ok 80000 := by
  repeat' first | apply And.intro | rfl

private def withProof (kind : ProofKind) (accepted : Evidence) := {emptyBook with
  records := [{disputedPayment with ground := .performance .pending accepted}],
  proofs := [{receipt with kind}]}
example :
    (withProof .receipt .pending).remaining pay (t 8) (t 15) = .ok 80000 ∧
    (withProof .carrier .pending).remaining pay (t 8) (t 15) = .error (.factNeeded disputedPayment.id) ∧
    (withProof .endorsedOriginal no).remaining pay (t 8) (t 15) = .error (.conflictingEntry receipt.id) ∧
    papers {exchange with
      receiptCured := some (t 13,.pending),instrumentCured := some (t 15,yes),endorsement := yes} 16 = .ok (noDuties,some 0,some 90000) ∧
    papers {exchange with doc := some {original with target := give}} 12 = .error .scope := by
  repeat' first | apply And.intro | rfl

end Obligations.DischargeExamples
