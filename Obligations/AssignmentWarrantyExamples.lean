import Obligations.AssignmentWarrantyRemedies
import Obligations.AssignmentSettlementExamples

namespace Obligations.AssignmentWarrantyExamples
open ClaimTransfer
open Surety (Moment)
private abbrev B := Bargain.Book String String String
private abbrev C := Warranty.Case String String String
private abbrev D := Warranty.Remedies String String String
private def t (day : Nat) (hour := 18) : Moment := ⟨day,hour⟩
private def original := AssignmentSettlementExamples.automobile
private def r := original.rights.head?.get (by decide)
private def old := original.contract.assignor
private def fund := original.contract.assignee
private def buyer := r.claim.debtor
private def id := r.claim.id
private def rub := r.claim.item
private def other := "второй фонд"
private def sale : B := {original with contract := {original.contract with description := {selection := .named id}}}
private def quiet : B := {sale with history := {sale.history with notices := [],payments := []}}
private def file (b : B) : C := {
  book := b,deal := b.contract.id,version := b.contract.version,right := id,inventoryThrough := t 25}
private def reasons (c : C) (day : Nat) (asOf := 25) :=
  (c.review (t day) (t asOf)).map (fun result => (result.phase,result.breaches.map Prod.fst,result.excluded))
private def refund (c : C) (reason : Warranty.Reason String) (extent := Warranty.Refund.allForSingleRight) : D := {
  deal := c.deal,version := c.version,right := id,buyer := fund,seller := old,currency := rub,completeThrough := t 25,
  assessment := some ⟨reason,t 8,t 8,extent⟩}
private def quote (c : C) (d : D) (day := 22) :=
  (c.recovery d (t day) (t 25)).map (fun x => (x.returnDue,x.lossDue))
private def wire (key : String) (time : Moment) (recipient : String) (qty : Nat) :=
  Entry.mk id key time (Posting.pay (Key := String) ⟨buyer,recipient,rub,qty,false⟩)
private def alreadyPaid := file {quiet with history := {quiet.history with payments := [wire "раннее погашение" (t 6) old 10000]}}
private def missing := file {quiet with rights := []}
private def noPower := file {quiet with rights := [{r with claim := {r.claim with creditor := other}}]}
private def delayed := {missing with timing := .future (t 12)}
private def absentCost : Entry String (Warranty.Loss String String) :=
  ⟨id,"проценты банку",t 10,⟨.absent,rub,t 11,620,120,0⟩⟩
private def expenses := {(refund missing .absent) with losses := [absentCost,absentCost]}
private def payback (key : String) (head : Warranty.Head String) (n : Nat) : Entry String (Warranty.Restored String String String) :=
  ⟨id,key,t 14,⟨head,old,fund,rub,n,none⟩⟩
example :
    reasons (file sale) 8 = .ok (.reviewed,[],[]) ∧
    reasons {file sale with promisedUnits := some 9000} 20 = .ok (.reviewed,[],[]) ∧
    reasons {file sale with promisedUnits := some 10000} 20 = .ok (.reviewed,[.insufficient],[]) ∧
    reasons alreadyPaid 7 = .ok (.reviewed,[.extinguished],[]) ∧
    reasons missing 6 = .ok (.awaitingTransfer,[],[]) ∧ reasons missing 7 = .ok (.reviewed,[.absent],[]) ∧
    reasons noPower 7 = .ok (.reviewed,[.unauthorized],[]) ∧
    reasons delayed 11 = .ok (.awaitingFuture,[],[]) ∧ reasons delayed 13 = .ok (.reviewed,[.absent],[]) ∧
    reasons {delayed with timing := .future (t 12) true} 13 = .ok (.reviewed,[],[]) ∧
    quote missing expenses = .ok (7000,500) ∧
    quote missing {expenses with restored := [payback "в" .price 2000,payback "у" (.damage absentCost.id) 100]} =
      .ok (5000,400) ∧
    quote missing {expenses with restored := [payback "в" .price 7001]} = .error .settlement ∧
    quote missing {expenses with assessment := some ⟨.absent,t 8,t 8,.attributed 7200⟩} = .error .allocation := by
  repeat' first | apply And.intro | rfl

private def datedQuote (c : C) (d : D) (known : Moment) :=
  (c.recovery d (t 22) known).map (fun r => (r.returnDue,r.lossDue))

private def laterRow (r : Entry String (Warranty.Restored String String String)) :=
  {r with event := {r.event with knownOn := some (t 25)}}

private def laterPayments := [laterRow (payback "в" .price 2000),laterRow (payback "у" (.damage absentCost.id) 100)]
private def conflictingCost := {absentCost with event := {absentCost.event with actual := 720,knownOn := t 25}}

example :
    let withPayments := {expenses with restored := laterPayments}
    let withConflict := {expenses with losses := [absentCost,conflictingCost]}
    datedQuote missing withPayments (t 25 17) = .ok (7000,500) ∧
      datedQuote missing withPayments (t 25) = .ok (5000,400) ∧
      datedQuote missing withConflict (t 25 17) = .ok (7000,500) ∧
      datedQuote missing withConflict (t 25) = .error .settlement ∧
      datedQuote (file quiet) withPayments (t 25 17) = .ok (0,0) ∧
      datedQuote (file quiet) withPayments (t 25) = .error .settlement := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Поздний документ подтверждает выплату или расход под тем же
номером. Изменение суммы в таком документе оставляет конфликт. -/
example :
    let first := payback "в" .price 2000
    let repeated := {expenses with
      restored := [first,laterRow first]
      losses := [absentCost,{absentCost with event := {absentCost.event with knownOn := t 25}}]}
    let conflict := {expenses with restored := [first,laterRow (payback "в" .price 2100)]}
    datedQuote missing repeated (t 25 17) = .ok (5000,500) ∧
      datedQuote missing repeated (t 25) = .ok (5000,500) ∧
      datedQuote missing conflict (t 25 17) = .ok (5000,500) ∧
      datedQuote missing conflict (t 25) = .error .settlement := by
  exact ⟨rfl,rfl,rfl,rfl⟩

example :
    let price := payback "возврат" .price 2000
    let damages := payback "платёж" (.damage absentCost.id) 100
    let another := {absentCost with id := "доставка",event := {absentCost.event with actual := 420}}
    let repeatCost := {absentCost with event := {absentCost.event with knownOn := t 25}}
    let archive := {expenses with
      losses := [absentCost,another,repeatCost]
      restored := [price,damages,laterRow price,laterRow damages]}
    datedQuote missing archive (t 25 17) = .ok (5000,700) ∧
      datedQuote missing archive (t 25) = .ok (5000,700) := by
  exact ⟨rfl,rfl⟩

private def twoCostPayments (lastPayment : Nat) :=
  let another := {absentCost with id := "доставка",event := {absentCost.event with actual := 420}}
  let first := payback "первый перевод" (.damage absentCost.id) 300
  let second := payback "оплата доставки" (.damage another.id) 150
  let finalPart := payback "остаток" (.damage absentCost.id) lastPayment
  quote missing {expenses with losses := [absentCost,another],restored := [first,second,finalPart]}

example : twoCostPayments 0 = .ok (7000,350) ∧ twoCostPayments 200 = .ok (7000,150) ∧
    twoCostPayments 201 = .error .settlement := by
  exact ⟨rfl,rfl,rfl⟩

private def mixedPayments (reverse : Bool) :=
  let another := {absentCost with id := "доставка",event := {absentCost.event with actual := 420}}
  let p := payback "возврат" .price 2000
  let a := payback "первый перевод" (.damage absentCost.id) 300
  let b := payback "оплата доставки" (.damage another.id) 150
  let rows := [a,p,b,laterRow a]
  datedQuote missing {expenses with losses := [absentCost,another],restored := if reverse then rows.reverse else rows} (t 25)

example : mixedPayments false = .ok (5000,350) ∧ mixedPayments true = .ok (5000,350) := by
  exact ⟨rfl,rfl⟩

example :
    let a := payback "первый перевод" (.damage absentCost.id) 300
    let b := payback "повторный перевод" (.damage absentCost.id) 201
    let early := {b with time := t 9,event := {b.event with units := 1}}
    quote missing {expenses with restored := [a,b]} = .error .settlement ∧
      quote missing {expenses with restored := [b,a]} = .error .settlement ∧
      quote missing {expenses with restored := [early,a]} = .error .settlement ∧
      quote missing {expenses with restored := [a,early]} = .error .settlement := by
  exact ⟨rfl,rfl,rfl,rfl⟩

private def sharedRefund (first second : Nat) (known : Moment) (returned : Nat := 0) (reverse : Bool := false) :=
  let cost := fun (id : String) amount stamp => {absentCost with
    id
    event := {absentCost.event with actual := 600, withoutBreach := 100, includedInRefund := amount, knownOn := stamp}}
  let a := cost "перевозка" first (t 11)
  let b := cost "хранение" second (t 25)
  let d := {refund missing .absent (.attributed 700) with
    losses := if reverse then [b,a,a] else [a,b,a], restored := [payback "возврат" .price returned]}
  datedQuote missing d known

example : sharedRefund 300 400 (t 25) = .ok (700,300) ∧
    sharedRefund 301 400 (t 25 17) = .ok (700,199) ∧
    sharedRefund 301 400 (t 25) = .error .allocation ∧
    sharedRefund 200 501 (t 25) = .error .loss ∧
    sharedRefund 300 400 (t 25) 600 = .ok (100,300) ∧
    sharedRefund 300 400 (t 25) 600 true = .ok (100,300) ∧
    sharedRefund 301 400 (t 25) 0 true = .error .allocation ∧
    ({absentCost.event with includedInRefund := 5}).allocateRefund (some "EUR") 700 = .error .allocation := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

example :
    let b := {expenses with restored := [payback "цена" .price 7000,payback "убытки" (.damage absentCost.id) 120]}
    missing.recoveryDuties b (t 22) (t 25) = .ok (none,some ⟨old,fund,.perform (rub,380)⟩) ∧
      missing.recoveryDuties {b with restored := payback "доплата" (.damage absentCost.id) 380 :: b.restored}
        (t 22) (t 25) = .ok (none,none) ∧
      missing.recoveryDuties {b with buyer := other} (t 22) (t 25) = .error .source := by
  exact ⟨rfl,rfl,rfl⟩

example :
    let b := {expenses with restored := [payback "цена" .price 6500]}
    let duty := fun n => some (Obligation.mk old fund (.perform (rub,n)))
    missing.recoveryDuties b (t 22) (t 25) = .ok (duty 500,duty 500) ∧
      missing.recoveryDuties {b with restored := payback "доплата" .price 100 :: b.restored}
        (t 22) (t 25) = .ok (duty 400,duty 500) ∧
      missing.recoveryDuties {b with restored := payback "доплата" (.damage absentCost.id) 100 :: b.restored}
        (t 22) (t 25) = .ok (duty 500,duty 400) := by
  exact ⟨rfl,rfl,rfl⟩

private def defect := Warranty.Reason.invalid "порок первоначальной сделки"
private def event (why : Warranty.Reason String) (occurred shown : Nat) : Warranty.Evidence String :=
  ⟨sale.contract.id,sale.contract.version,id,why,t occurred,t shown⟩
private def damaged : C := {file quiet with facts := [event defect 2 9]}
private def waived : Warranty.Exclusion String := ⟨defect,true,true,true,false,some (t 4)⟩
private def modern : C := {damaged with edition := .sinceJune2018,exclusions := [waived]}
private def tradeDefence : Defences.Ground String String :=
  ⟨"недопоставка",id,buyer,.original,old,t 5,some (t 9),true⟩
private def shortDelivery : C :=
  let c := file quiet
  {c with facts := (c.objectionEvidence tradeDefence true (t 10)).toList}
private def shortReason := Warranty.Reason.objection tradeDefence.id
private def apportioned := refund shortDelivery shortReason (.proportional 2 10)
example :
    reasons damaged 7 7 = .ok (.reviewed,[],[]) ∧ reasons damaged 7 9 = .ok (.reviewed,[defect],[]) ∧
    reasons {damaged with exclusions := [waived]} 10 = .ok (.reviewed,[defect],[]) ∧
    reasons modern 10 = .ok (.reviewed,[],[defect]) ∧
    reasons {modern with exclusions := [{waived with businessForBothUnderlyingParties := false}]} 10 =
      .ok (.reviewed,[defect],[]) ∧
    reasons {modern with exclusions := [{waived with warnedOn := some (t 8)}]} 10 = .ok (.reviewed,[defect],[]) ∧
    reasons {modern with facts := [event defect 2 9,event (.promisedCondition "справка") 12 12]} 13 =
      .ok (.reviewed,[.promisedCondition "справка"],[defect]) ∧
    quote shortDelivery apportioned = .ok (1400,0) ∧
    quote {shortDelivery with acceptedObjections := [tradeDefence.id]} apportioned = .ok (0,0) ∧
    (file quiet).objectionEvidence {tradeDefence with debtor := old} true (t 10) = none := by
  repeat' first | apply And.intro | rfl

private def rival (stamp : Moment) (recipient := other) (key := "другой договор") : B :=
  let c := {quiet.contract with id := key,assignee := recipient,closing := .underContract (.notBefore stamp)}
  let declaration := fun who toParty => Bargain.Declaration.mk c.id c.version c.document .contract who toParty (t 5)
  {quiet with contract := c,facts := {completeThrough := t 25,declarations := [declaration old recipient,declaration recipient old]}}
private def second := rival (t 5)
private def race (offers : List B) : Priority.Race String String String := ⟨r,sale.history,offers⟩
private def winner (offers : List B) (day : Nat) :=
  ((race offers).atTime (t day) (t 25)).map (fun o => o.first.map (fun w => (w.recipient,w.time,w.units)))
private def lost := {file sale with rivals := [second]}
private def knowledge (who : String) (how : Priority.Awareness) (when proved : Nat) : Priority.Knowledge String String :=
  ⟨id,second.contract.id,who,how,t when,t proved⟩
private def risk (facts : List (Priority.Knowledge String String)) (known := 22) :=
  ((race [sale,second]).riskAt "при переходе" facts (t 25) (t 7) (t known)).map
    (fun o => o.map (fun k => (k.paidTo,k.amountPaid,k.assignorBears,k.recipientBears)))
example :
    winner [sale,second] 4 = .ok none ∧ winner [sale,second] 5 = .ok (some (other,t 5,10000)) ∧
    winner [second,sale] 22 = .ok (some (other,t 5,10000)) ∧
    winner [sale,rival (t 7 10)] 10 = .error .sameMoment ∧
    winner [sale,rival (t 7 10),rival (t 5) "банк" "банк-договор"] 10 = .ok (some ("банк",t 5,10000)) ∧
    reasons lost 10 = .ok (.reviewed,[.assignedEarlier second.contract.id],[]) ∧
    quote lost (refund lost (.assignedEarlier second.contract.id)) = .ok (7000,0) ∧
    risk [knowledge old .knew 5 5,knowledge fund .shouldHaveKnown 6 10] 7 =
      .ok (some (fund,1000,true,false)) ∧
    risk [knowledge old .knew 5 5,knowledge fund .shouldHaveKnown 6 10] =
      .ok (some (fund,1000,true,true)) ∧
    risk [knowledge old .knew 9 9] = .ok (some (fund,1000,false,false)) := by
  repeat' first | apply And.intro | rfl

private def guarantee : Surety.Terms String String := {
  id := "поручительство",debtor := buyer,creditor := fund,surety := old,formation := .writtenAgreement,
  scope := .specified id,effectiveFrom := 4,totalPaymentLimit := some 4500}
private def guaranteed (c : C) (g : Option (Surety.Terms String String)) (day : Nat) (refs : List String := []) :=
  c.suretyPrincipal g (t day) (t day) refs
private def principalPayment : Entry String (Posting String String String) :=
  ⟨id,"выплата поручителя",t 22,.paidForDebtor ⟨old,fund,rub,1200,false⟩⟩
private def covered := file {sale with history := {sale.history with payments := principalPayment :: sale.history.payments}}
example :
    guaranteed (file sale) none 21 = .ok none ∧ guaranteed (file sale) (some guarantee) 20 = .ok none ∧
    guaranteed (file sale) (some guarantee) 21 = .ok (some ⟨old,fund,.perform 4000⟩) ∧
    guaranteed covered (some guarantee) 22 [principalPayment.id] = .ok (some ⟨old,fund,.perform 2800⟩) ∧
    guaranteed (file sale) (some {guarantee with totalPaymentLimit := some 3500}) 21 =
      .ok (some ⟨old,fund,.perform 3500⟩) ∧
    guaranteed (file sale) (some {guarantee with route := .subsidiary}) 21 = .ok none ∧
    guaranteed lost (some guarantee) 21 = .ok none ∧
    guaranteed (file sale) (some {guarantee with formation := .oralAgreement}) 21 = .error (.surety .invalidWriting) := by
  repeat' first | apply And.intro | rfl


private def tyres := Future.Right.salePrice (Sale.mk old buyer "комплект шин" 10000)
  "поставка шин" "цена партии" rub (t 2 9) r.exercise
private def tyreBook : B := {quiet with
  rights := [tyres],contract := {quiet.contract with description := {selection := .named tyres.claim.id}}}
private def shipmentGround := {tradeDefence with right := tyres.claim.id}
private def shipment : C := {file tyreBook with right := tyres.claim.id, facts := [
  ⟨tyreBook.contract.id,tyreBook.contract.version,tyres.claim.id,.objection shipmentGround.id,t 5,t 10⟩]}
private def tenTyres : ReciprocalPerformance.Exchange String Nat :=
  ⟨old,buyer,10,1000,by decide,by decide,fun n => n,fun n => n⟩
private def onDelivery (journal : ReciprocalPerformance.Journal) (established : Bool) : Except Warranty.Problem (Nat × Nat) := do
  let a ← shipment.deliveryAssessment tyres.contract shipmentGround tenTyres journal (t 12) (t 13) established
  let d := {(refund shipment shortReason) with right := tyres.claim.id,assessment := some a}
  quote shipment d
example :
    onDelivery [⟨.provider,5,8⟩] true = .ok (1400,0) ∧
    onDelivery [⟨.provider,5,8⟩,⟨.provider,11,1⟩] true = .ok (700,0) ∧
    onDelivery [⟨.provider,5,8⟩] false = .error .evidence ∧
    quote shortDelivery (refund shortDelivery shortReason (.proportional 1 3)) = .error .allocation ∧
    guaranteed covered (some guarantee) 22 = .error .settlement ∧
    quote missing {expenses with losses := [absentCost,{absentCost with event := {absentCost.event with actual := 900}}]} =
      .error .settlement := by repeat' first | apply And.intro | rfl

private def lateRight := {r with arose := t 14,available := t 14}
private def late := {delayed with book := {quiet with rights := [lateRight]}}
private def afterOrigin := {delayed with book := {quiet with rights := [{r with arose := t 9,available := t 9}]}}
private def exchanged : C :=
  let terms := {quiet.contract with basis := .exchange "акции, шт." 70,closing := .underContract .onAvailability}
  let receipt : Entry String (Bargain.PriceReceipt String String String) :=
    ⟨terms.id,"акции",t 6,⟨terms.version,fund,old,"акции, шт.",70,false⟩⟩
  file {quiet with contract := terms,rights := [],facts := {quiet.facts with payments := [receipt]}}
example :
    reasons afterOrigin 8 = .ok (.awaitingFuture,[],[]) ∧ reasons afterOrigin 9 = .ok (.reviewed,[],[]) ∧
    reasons late 13 = .ok (.reviewed,[.absent],[]) ∧
    guaranteed late (some guarantee) 21 = .ok (some ⟨old,fund,.perform 4500⟩) ∧
    (exchanged.recovery {(refund exchanged .absent) with losses := [absentCost]} (t 22) (t 22)).map
      (fun x => x.duties old fund (fun unit n => (unit,n))) =
      .ok (some ⟨old,fund,.perform ("акции, шт.",70)⟩,some ⟨old,fund,.perform (rub,500)⟩) ∧
    reasons {damaged with facts := [{(event defect 2 9) with version := "другая редакция"}]} 10 =
      .ok (.reviewed,[],[]) ∧
    reasons {damaged with facts := [event defect 8 9]} 10 = .error .evidence := by
  repeat' first | apply And.intro | rfl

private def falseLetter : Notice String String := {
  deal := sale.contract.id,right := id,sender := old,addressedTo := buyer,namedCreditor := fund,identifiesScope := true,
  form := .signedPaper,sent := t 7 11,delivery := .received (t 8 9)}
private def disputed : Priority.Race String String String := {
  right := r,offers := [sale,second],history := {quiet.history with
    notices := [falseLetter],payments := [wire "позднему" (t 8) fund 1400,wire "первому" (t 9) other 600]}}
private def finding (basis : Priority.Protection) : Priority.DebtorFinding String String :=
  ⟨id,"позднему",second.contract.id,sale.contract.id,fund,basis,t 10⟩
private def account (x : Priority.Race String String String) (e : List (Priority.DebtorFinding String String))
    (cut asOf : Nat) :=
  (x.positionAt (t cut) (t asOf) e).map (fun p => p.map (fun a => (a.holder,a.assigned,a.discharged,a.actuallyReceived)))
example :
    account disputed [] 7 10 = .ok (some (some other,10000,0,0)) ∧
    account disputed [] 9 9 = .error .debtorEvidence ∧
    account disputed [finding .reliedOnLetter] 9 10 = .ok (some (some other,8000,2000,600)) ∧
    account disputed [finding (.established 0)] 9 10 = .ok (some (some other,9400,600,600)) ∧
    account disputed [finding (.established 700)] 9 10 = .ok (some (some other,8700,1300,600)) ∧
    account disputed [finding (.established 1401)] 9 10 = .error .debtorEvidence ∧
    account {disputed with history := {disputed.history with notices := [{falseLetter with sender := fund}]}}
      [finding .reliedOnLetter] 9 10 = .error .debtorEvidence ∧
    account disputed [finding .reliedOnLetter,finding (.established 0)] 9 10 = .error .debtorEvidence := by
  repeat' first | apply And.intro | rfl

private def voidForm (b : B) (agreed : Moment) : B :=
  let facts : Formality.FileFacts String String := {
    source := r.contract,originalForm := some .notarial,agreed,completeThrough := t 25,formSettledOn := some agreed}
  {b with groundForm := some ⟨id,facts⟩}
private def earlyLetter := {falseLetter with deal := second.contract.id,namedCreditor := other,sent := t 5,delivery := .received (t 6 9)}
private def beforeWinner (posting : Posting String String String) : Priority.Race String String String :=
  {disputed with offers := [sale,voidForm second (t 5)],history := {quiet.history with
    notices := [earlyLetter],payments := [⟨id,"до настоящей уступки",t 6,posting⟩]}}
private def transferredBefore (posting : Posting String String String) :=
  ((beforeWinner posting).atTime (t 9) (t 10)).map (fun o => o.first.map (fun g => (g.recipient,g.units)))
example :
    account {disputed with offers := [voidForm sale (t 4 10),second]} [finding .reliedOnLetter] 9 10 =
      .ok (some (some other,8000,2000,600)) ∧
    transferredBefore (.pay ⟨buyer,other,rub,1400,false⟩) = .error .debtorEvidence ∧
    transferredBefore (.protectedAtOther old ⟨buyer,other,rub,1400,false⟩ 1400) = .ok (some (fund,8600)) ∧
    transferredBefore (.protectedAtOther old ⟨buyer,other,rub,10000,false⟩ 10000) = .ok none := by
  repeat' first | apply And.intro | rfl

end Obligations.AssignmentWarrantyExamples
