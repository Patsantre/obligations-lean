import Obligations.FutureClaim

namespace Obligations.FutureClaimExamples
open ClaimTransfer ClaimTransfer.Future
open Surety (Moment)
private abbrev R := Right String String String
private abbrev D := Deal String String String
private abbrev H := History String String String
private abbrev Limits := Restrictions String String
private def t (day : Nat) (hour := 18) : Moment := ⟨day,hour⟩
private def maker := "автозавод"
private def dealer := "дилер"
private def fund := "фонд"
private def intermediary := "торговый дом"
private def rub := "RUB"
private def sale : Sale String String := ⟨maker,dealer,"Север",90000⟩
private def due (day : Nat) : ExerciseTerms := {maturity := .fixed ⟨day,day,Nat.le_refl _⟩}
private def car := Right.salePrice sale "продажа А" "А" rub (t 8 9) (due 20)
private def second := Right.salePrice {sale with buyer := "дилер 2",price := 60000} "продажа Б" "Б" rub (t 11) (due 22)
private def excluded := Right.salePrice {sale with item := "другая модель"} "продажа В" "В" rub (t 8) (due 20)
private def deal : D := {
  id := "финансирование",assignor := maker,assignee := fund,agreed := t 1
  description := {selection := .each,category := some "Север",debtors := some [dealer,"дилер 2"]}}
private def delay := {deal with clock := .notBefore (t 12)}
private def register : Register String := ⟨t 30,[],[]⟩
private def wire (right id : String) (time : Moment) (who : String) (n : Nat) (payer := dealer) :=
  Entry.mk right id time (Posting.pay (Key := String) ⟨payer,who,rub,n,false⟩)
private def notice (id right seller buyer : String) (sent arrival : Moment) : Notice String String := {
  deal := id,right,sender := seller,addressedTo := dealer,namedCreditor := buyer,identifiesScope := true,
  form := .authenticatedElectronic,sent,delivery := .received arrival}
private def h : H := {
  register,notices := [notice deal.id "А" maker fund (t 12) (t 13 8)]
  payments := [wire "А" "при продаже" (t 8 9) maker 10000,wire "А" "в фонд" (t 13 9) fund 20000,
               wire "Б" "по Б" (t 14) fund 7000 "дилер 2"]}
private def report (d : D) (r : R) (history : H) (cut asOf : Moment) (limits : Limits := {}) := do
  let snap ← d.atTime r history cut asOf limits
  let some f := snap.file | return (snap.stage,none)
  let s ← (f.atTime cut).mapError Problem.account
  return (snap.stage,some (s.finding,s.holder,s.holderBalance,s.retained,s.toForward,s.misdirected))
private def titles (d : D) (day : Nat) (limits : Limits := {}) :=
  (d.atTime car h (t day) (t day) limits).bind Snapshot.provenance
private def claims (d : D) (r : R) (day : Nat) := do
  let snap ← d.atTime r h (t day) (t day)
  let some f := snap.file | return none
  return some (← (f.enforceableClaims r.exercise (t day) (fun _ n => n)).mapError Problem.account)

example :
    report deal car h (t 1) (t 1) = .ok (.notArisen,none) ∧
    report deal car h (t 8 8) (t 8) = .ok (.notArisen,none) ∧
    report deal car h (t 8 9) (t 8) = .ok (.identified .futureAtOrigin (t 8 9),some (.passed,fund,80000,0,10000,0)) ∧
    titles deal 8 = .ok [⟨maker,t 8 9,90000⟩,⟨fund,t 8 9,90000⟩] ∧
    report delay car h (t 8) (t 8) = .ok (.awaitingTransfer,some (.noEvent,maker,80000,0,0,0)) ∧
    titles delay 12 = .ok [⟨maker,t 8 9,90000⟩,⟨fund,t 12,80000⟩] ∧
    report delay car h (t 13) (t 13) = .ok (.identified .futureAtOrigin (t 12),some (.passed,fund,60000,0,0,0)) ∧
    claims deal car 19 = .ok (some (.notDue,none,none)) ∧
    claims deal car 20 = .ok (some (.enforceable,none,some ⟨dealer,fund,.perform 60000⟩)) := by
  repeat' first | apply And.intro | rfl

example :
    let paid : H := {register,payments := [wire "А" "вся цена" (t 8 9) maker 90000]}
    let restricted : Limits := {identity := .essential,knewMissingFor := [dealer]}
    report delay car paid (t 12) (t 12) =
      .ok (.identified .futureAtOrigin (t 12),some (.noExistingBalance,maker,0,0,0,0)) ∧
    report deal car {register} (t 9) (t 9) restricted =
      .ok (.identified .futureAtOrigin (t 8 9),some (.challengeable .statutoryApproval,fund,90000,0,0,0)) ∧
    titles deal 8 {scope := {principal := .amount 0}} = .ok [⟨maker,t 8 9,90000⟩] := by
  repeat' first | apply And.intro | rfl

private def holdings (d : D) (rs : List R) (day : Nat) :=
  (d.portfolio rs h (t day) (t day)).map (List.map (fun r => (r.right,r.acquired,r.remaining)))
private def selected (rule : Selection String) := {deal with description := {deal.description with selection := rule}}
private def reg (xs : List (Designation String)) : H := {h with register := {register with designations := xs}}
private def mark (right : String) (day known : Nat) : Designation String := ⟨deal.id,"лот",right,t day,t known⟩
private def entry := selected (.register "лот")
private def perRegister := {entry with clock := delay.clock}
private def stage (d : D) (r : R) (history : H) (day known : Nat) := d.stage r history.register (t day) (t known)

example :
    holdings deal [car,second,excluded] 7 = .ok [] ∧
    holdings deal [car,second,excluded] 14 = .ok [("А",90000,60000),("Б",60000,53000)] ∧
    holdings (selected (.named "А")) [second,car] 14 = .ok [("А",90000,60000)] ∧
    holdings deal [car,car] 14 = .error .conflictingRights ∧
    stage (selected .unspecifiedOne) car h 8 8 = .error .identityEvidence ∧
    stage entry car (reg [mark "А" 10 14]) 14 14 = .error .identityEvidence ∧
    stage perRegister car (reg [mark "А" 10 14]) 12 12 = .error .identityEvidence ∧
    stage perRegister car (reg [mark "А" 10 14]) 12 14 = .ok (.identified .futureAtOrigin (t 12)) ∧
    stage perRegister second (reg [mark "А" 10 14]) 12 14 = .ok .outsideDescription ∧
    stage perRegister car (reg [mark "А" 10 14,mark "Б" 10 15]) 12 14 = .ok (.identified .futureAtOrigin (t 12)) ∧
    stage perRegister car (reg [mark "А" 10 14,mark "Б" 10 15]) 12 15 = .error .conflictingDesignation ∧
    stage perRegister car h 14 31 = .error .incompleteHistory := by repeat' first | apply And.intro | rfl

private def conditionalDeal := {deal with clock := .onEvent "оплата финансирования"}
private def trigger (right : Option String) (day : Nat) : Trigger String :=
  ⟨deal.id,"оплата финансирования",right,t day⟩
private def triggered (rows : List (Trigger String)) := {h with register := {register with triggers := rows}}
private def earlyNotice := {(notice deal.id "А" maker fund (t 5) (t 6)) with clearFutureDate := true}
private def afterAdvance := Right.salePrice sale "продажа А" "А" rub (t 8 9) (due 20) 10000
example :
    stage conditionalDeal car (triggered [trigger (some "Б") 9]) 14 14 = .ok .awaitingTransfer ∧
    stage conditionalDeal car (triggered [trigger none 13,trigger (some "А") 10]) 14 14 =
      .ok (.identified .futureAtOrigin (t 10)) ∧
    stage conditionalDeal car (triggered [trigger none 5]) 14 14 = .ok (.identified .futureAtOrigin (t 8 9)) ∧
    stage {deal with statute := some ("спецзакон",none)} car h 8 8 = .error .specialLaw ∧
    stage {delay with statute := some ("спецзакон",some .onAvailability)} car h 8 8 =
      .ok (.identified .futureAtOrigin (t 8 9)) ∧
    report deal car {h with notices := [earlyNotice]} (t 8) (t 8) =
      .ok (.identified .futureAtOrigin (t 8 9),some (.passed,fund,90000,0,0,10000)) ∧
    report deal afterAdvance {register} (t 8) (t 8) =
      .ok (.identified .futureAtOrigin (t 8 9),some (.passed,fund,80000,0,0,0)) ∧
    titles deal 8 {terms := {assignmentForbidden := true}} = .ok [⟨maker,t 8 9,90000⟩] ∧
    titles delay 12 {scope := {principal := .fraction 1 2}} = .ok [⟨maker,t 8 9,90000⟩,⟨fund,t 12,40000⟩] := by
  repeat' first | apply And.intro | rfl

-- Выданный заём уже принадлежит заимодавцу, хотя срок возврата ещё не наступил.
private def loan : Security.Installments String String :=
  ⟨"З",dealer,maker,2,90000,[⟨20,90000⟩],by decide,[]⟩
private def existing : R := {claim := Claim.ofPosition (loan.position 2) rub,contract := "заём",category := "заём",
                             arose := t 2,available := t 2,exercise := due 20}
private def debtSale : D := {deal with agreed := t 5,description := {selection := .named loan.id}}
example : (loan.position 5).due = 0 ∧ stage debtSale existing h 4 4 = .ok .beforeAgreement ∧
    stage debtSale existing h 5 5 = .ok (.identified .existing (t 5)) ∧
    claims debtSale existing 5 = .ok (some (.notDue,none,none)) ∧
    claims debtSale existing 20 = .ok (some (.enforceable,none,some ⟨dealer,fund,.perform 90000⟩)) := by
  repeat' first | apply And.intro | rfl

private def purchase : D := {deal with id := "покупка",assignee := intermediary,agreed := t 9}
private def resale : D := {deal with assignor := intermediary}
private def common : H := {
  register,notices := [notice purchase.id "А" maker intermediary (t 9) (t 10 8),
                       notice resale.id "А" intermediary fund (t 10) (t 11 8)],
  payments := [wire "А" "заводу" (t 8 9) maker 10000,wire "А" "до письма" (t 9) maker 5000,
               wire "А" "посреднику" (t 10 9) intermediary 7000,wire "А" "фонду" (t 11 9) fund 20000]}
private def first : File String String String :=
  ((purchase.atTime car common (t 25) (t 25)).toOption.bind Snapshot.file).get (by decide)
private def chain (d : D) (day : Nat) := d.afterPurchase car first register (t day) (t day)
private def chainBalance (d : D) (day : Nat) := do
  let (stage,series) ← chain d day
  let s ← (series.atTime (t day)).mapError Problem.account
  return (stage,s.account.holder,s.account.holderBalance,s.collected maker fund,s.collected intermediary fund)
private def steps (d : D) (day : Nat) := do
  let (_,series) ← chain d day
  return (← (series.transfersAt (t day)).mapError Problem.account).map (fun (s : ClaimTransfer.Stage String String) => (s.proposal.id,s.proposal.move.effective,s.quantity))
example :
    chainBalance resale 8 = .ok (.notAcquired,maker,80000,0,0) ∧
    steps resale 9 = .ok [(purchase.id,t 9,80000),(resale.id,t 9,80000)] ∧
    chainBalance resale 9 = .ok (.identified .futureAcquisition (t 9),fund,75000,5000,0) ∧
    chainBalance resale 10 = .ok (.identified .futureAcquisition (t 9),fund,68000,5000,7000) ∧
    chainBalance resale 11 = .ok (.identified .futureAcquisition (t 9),fund,48000,5000,7000) ∧
    steps {resale with clock := .notBefore (t 12)} 12 =
      .ok [(purchase.id,t 9,80000),(resale.id,t 12,68000)] := by repeat' first | apply And.intro | rfl

private def secured : IndependentGuarantee.Terms String String := {
  id := "гарантия",kind := .bankGuarantee,issued := 2,principal := dealer,beneficiary := maker,guarantor := "банк",
  secured := car.claim.id,subject := .money rub,quantity := .fixed 90000,validity := ⟨.dispatch,.dated 30⟩,callEvent := "неуплата"}
private def holderByHistory (documentOrder : Bool) := do
  let (_,series) ← chain resale 11
  let history ← (series.mainHistory (t 11)).mapError Problem.account
  let checked := if documentOrder then history else {history with immediate := []}
  return (checked.atTime secured (t 11)).map IndependentGuarantee.Cession.Title.holder
private def legacy := {first with opening := t 8,opensBeforeEntries := false,claim := {first.claim with quantity := 80000}}
example :
    holderByHistory true = .ok (.ok fund) ∧
    holderByHistory false = .ok (.error .inconsistentMainHistory) ∧
    (car.acquired legacy).map (fun r => r.claim.quantity) = .ok 80000 ∧
    (car.acquired {legacy with claim := {legacy.claim with debtor := "другой должник"}}).map (fun r => r.claim.quantity) =
      .error .differentSource ∧
    (deal.afterPurchase car first register (t 10) (t 10)).map Prod.fst = .ok .outsideDescription := by
  repeat' first | apply And.intro | rfl

end Obligations.FutureClaimExamples
