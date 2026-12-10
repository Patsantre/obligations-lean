import Obligations.DebtAssumptionDefences
import Obligations.AssignmentSettlementExamples

namespace Obligations.DebtAssumptionExamples
open DebtAssumption
open Surety (Moment)
private abbrev A := Agreement String String
private abbrev F := File String String String
private def t (day : Nat) (hour := 18) : Moment := ⟨day,hour⟩
private def book := AssignmentSettlementExamples.automobile
private def car := book.rights.head?.get (by decide)
private def asset := car.claim.id
private def fund := book.contract.assignee
private def dealer := car.claim.debtor
private def parent := "материнская компания дилера"
private def rub := car.claim.item
private def src := ((Source.fromAssignee book asset (t 8) (t 25) (t 25)).toOption).get (by decide)
private def ref : Ref String String := ⟨car.contract,asset,"перевод цены","редакция 1",fund,dealer,parent⟩
private def terms (signers : Signers) (clause := Clause.ordinary) : A := ⟨ref,signers,⟨true,true,true⟩,clause,none⟩
private def assent (who : String) (stamp : Moment) : Assent String String := ⟨ref,who,stamp⟩
private def agreed (a : A) : Facts String String := {
  completeThrough := t 25,assents := a.participants.map (fun who => ⟨a.ref,who,if who == parent then t 14 10 else t 13⟩)}
private def file (a : A) : F := {debt := src,agreement := a,facts := agreed a}
private def message (kind : MessageKind) (who toParty : String) (sent delivered : Moment) : Message String String :=
  ⟨ref,kind,who,toParty,sent,.received delivered,delivered⟩
private def consent : Advance String String := ⟨"согласие в договоре",car.contract,asset,fund,dealer,some [parent],t 10,none,true⟩
private def notice := message .completedTransfer parent fund (t 14 11) (t 16 9)
private def pre : F :=
  let f := file (terms .debtors)
  {f with facts := {f.facts with advance := [consent],messages := [notice]}}
private def decision (f : F) (cut asOf : Moment) := (f.agreement.decide f.facts cut asOf).map
  (fun d => (d.finding,d.mode,d.effective,d.releaseDeclined))
private def onDay (f : F) (day : Nat) := decision f (t day) (t 25)
private def pay (key : String) (time : Moment) (who : String) (n : Nat) (cap : Capacity String String := .principal) :
    ClaimTransfer.Entry String (Posting String String String) := ⟨asset,key,time,.external ⟨who,fund,rub,n,cap⟩⟩
private def returnToNew (key : String) (day : Nat) (head : Head) (item : String) (n : Nat) :
    ClaimTransfer.Entry String (Posting String String String) := ⟨asset,key,t day,.internalPayment head dealer parent item n⟩
private def owing (f : F) (day : Nat) (demand : Option (PrimaryDemand String String) := none) :=
  (f.claims (t day) (t 25) (fun _ n => n) demand).map (fun s => (s.remaining,s.againstOriginal,s.againstIncoming))
private def debt (who : String) (n : Nat) : Option (Obligation String Nat) := some ⟨who,fund,.perform n⟩
private def inside (f : F) (day : Nat) (dueOnly := false) :=
  (f.inside (t day) (t 25) (fun unit n => (unit,n)) dueOnly).map (fun s =>
    (s.balance.transferred,s.balance.reimbursed,s.subrogation,s.compensation))

example :
    src.claim.quantity = 6000 ∧ src.carried.map (fun e => e.id) = ["после письма","пересылка 1","пересылка 2","новому"] ∧
    owing pre 10 = .ok (6000,none,none) ∧ owing pre 11 = .ok (5000,none,none) ∧
    owing pre 12 = .ok (4000,none,none) ∧ onDay pre 13 = .ok (.notAgreed,.originalOnly,none,false) ∧
    onDay pre 14 = .ok (.awaitingNotice,.originalOnly,none,false) ∧
    decision pre (t 16 8) (t 25) = .ok (.awaitingNotice,.originalOnly,none,false) ∧
    decision pre (t 16 9) (t 25) = .ok (.transferred,.replacement,some (t 16 9),false) ∧
    owing pre 20 = .ok (4000,none,debt parent 4000) ∧
    owing (file (terms .debtors)) 20 = .ok (4000,debt dealer 4000,none) ∧
    onDay {pre with facts := {pre.facts with advance := [{consent with eligible := some ["иная компания"]}]}} 16 =
      .ok (.noConsent,.originalOnly,none,false) ∧
    onDay {pre with facts := {pre.facts with messages := [{notice with recipient := book.contract.assignor}]}} 16 =
      .ok (.awaitingNotice,.originalOnly,none,false) ∧
    onDay {pre with facts := {pre.facts with messages := [{notice with delivery := .unproved}]}} 20 =
      .error .delivery := by repeat' first | apply And.intro | rfl

private def withdrawn (toParty : String) (stamp : Moment) : Withdrawal String String :=
  ⟨consent.id,fund,toParty,t 12,.received stamp,stamp⟩
private def revoked (binding : Bool) (withdrawals : List (Withdrawal String String)) : F :=
  {pre with facts := {pre.facts with advance := [{consent with contractuallyBinding := binding}],withdrawals}}
private def both := [withdrawn dealer (t 13),withdrawn parent (t 13)]
private def authorizes := message .consentToThisDeal fund dealer (t 14 10) (t 14 10)
private def inOne := {pre with facts := {pre.facts with advance := [],messages := [authorizes]}}
def automobileAssumption (clause := Clause.ordinary) := file (terms .creditorAndIncoming clause)
private def joint := automobileAssumption .ordinary
private def replaced := automobileAssumption .release
private def subsidiary := file (terms .creditorAndIncoming .subsidiary)
private def decline := message .declineRelease dealer fund (t 16) (t 17)
private def retained := {replaced with facts := {replaced.facts with messages := [decline]}}
example :
    onDay (revoked true both) 17 = .ok (.transferred,.replacement,some (t 16 9),false) ∧
    onDay (revoked false both) 17 = .ok (.noConsent,.originalOnly,none,false) ∧
    onDay (revoked false [withdrawn dealer (t 13)]) 17 = .ok (.transferred,.replacement,some (t 16 9),false) ∧
    onDay inOne 14 = .ok (.transferred,.replacement,some (t 14 10),false) ∧
    onDay joint 14 = .ok (.transferred,.solidary,some (t 14 10),false) ∧
    onDay (file (terms .three)) 14 = .ok (.transferred,.replacement,some (t 14 10),false) ∧
    onDay (file {terms .creditorAndIncoming with business := ⟨true,false,true⟩}) 14 = .ok (.notBusiness,.originalOnly,none,false) ∧
    onDay {joint with facts := {joint.facts with assents := [assent parent (t 14),{assent fund (t 13) with ref := {ref with version := "иная"}}]}} 14 =
      .ok (.notAgreed,.originalOnly,none,false) ∧
    onDay retained 16 = .ok (.transferred,.replacement,some (t 14 10),false) ∧
    onDay retained 17 = .ok (.transferred,.solidary,some (t 14 10),true) := by repeat' first | apply And.intro | rfl

private def remittances := [pay "материнская" (t 21) parent 1500,pay "дилер" (t 22) dealer 400,
  returnToNew "возмещение" 23 .subrogation rub 500]
private def paid := {joint with journal := remittances}
private def primaryCall : PrimaryDemand String String := ⟨ref,fund,parent,t 20 9,some (t 21 9),none,300⟩
private def internalDuty (item : String) (n : Nat) : Option (Obligation String (String × Nat)) :=
  some ⟨dealer,parent,.perform (item,n)⟩
private def compensated (f : F) : F := {f with internalTerms := some {
  ref,effective := t 14 10,provedOn := t 14 10,rule := .compensate "акция" 1 100,
  due := some {maturity := .fixed ⟨24,24,by decide⟩}}}
example :
    owing paid 20 = .ok (4000,debt dealer 4000,debt parent 4000) ∧
    owing paid 21 = .ok (2500,debt dealer 2500,debt parent 2500) ∧
    owing paid 23 = .ok (2100,debt dealer 2100,debt parent 2100) ∧
    inside paid 23 = .ok (1500,500,internalDuty rub 1000,none) ∧
    inside {replaced with journal := [pay "материнская" (t 21) parent 1500]} 21 = .ok (0,0,none,none) ∧
    owing subsidiary 20 (some primaryCall) = .ok (4000,none,debt parent 4000) ∧
    owing subsidiary 21 (some primaryCall) = .ok (4000,debt dealer 3700,debt parent 4000) ∧
    owing subsidiary 21 (some {primaryCall with refused := none,reasonableTimeEnds := some (t 21)}) =
      .ok (4000,none,debt parent 4000) ∧
    owing subsidiary 22 (some {primaryCall with refused := none,reasonableTimeEnds := some (t 21)}) =
      .ok (4000,debt dealer 3700,debt parent 4000) ∧
    inside (compensated {joint with journal := [pay "материнская" (t 21) parent 1500]}) 21 true =
      .ok (0,0,none,none) ∧
    inside (compensated {replaced with journal := [pay "материнская" (t 21) parent 1500,
      returnToNew "акции" 24 .compensation "акция" 5]}) 24 true = .ok (0,0,none,internalDuty "акция" 10) ∧
    owing {paid with journal := remittances ++ remittances.reverse} 23 = owing paid 23 ∧
    inside {joint with journal := [pay "преждевременный" (t 12 20) parent 600 (.third dealer)]} 20 = .ok (0,0,none,none) := by
  repeat' first | apply And.intro | rfl

private def ambiguous := file (terms .creditorAndIncoming .assumptionOrSurety)
private def guarantee : Surety.Terms String String := {
  id := ref.agreement,debtor := dealer,creditor := fund,surety := parent,formation := .writtenAgreement,
  scope := .specified asset,effectiveFrom := 14,totalPaymentLimit := some 2000}
private def asSurety (f : F) (g := guarantee) (day := 21) := f.suretyPrincipal g (t day) (t 25)
private def originalForm : ClaimTransfer.Formality.FileFacts String String := {
  source := car.contract,originalForm := some .notarial,originalRegistry := some "реестр",
  agreed := t 14 10,completeThrough := t 25,formSettledOn := some (t 14 10)}
private def formRef : ClaimTransfer.Formality.Reference String String := ⟨car.contract,ref.agreement,fund,parent,some [asset]⟩
private def instrument : ClaimTransfer.Formality.Instrument String String :=
  ⟨formRef,t 14 10,t 14 10,.notarized true true⟩
private def registered : ClaimTransfer.Formality.RegistryEntry String String := ⟨formRef,"реестр",.registered,t 18⟩
private def usingForm (f : F) (form : Form String String) : F := {f with facts := {f.facts with form := some form}}
private def notarized := usingForm joint {ref,facts := {originalForm with instruments := [instrument],entries := [registered]}}
private def publicity (f : F) (day : Nat) := f.agreement.registration f.facts "третье лицо" (t day) (t 25) .neitherKnewNorShouldKnow
private def threeForm : Form String String := {
  ref,facts := {originalForm with instruments := [{instrument with ref := {formRef with assignor := dealer}}]},
  instrumentParties := fun _ => some [dealer,parent]}
example :
    onDay ambiguous 15 = .ok (.surety,.originalOnly,none,false) ∧
    owing ambiguous 21 = .ok (4000,debt dealer 4000,none) ∧ asSurety ambiguous = .ok (debt parent 2000) ∧
    asSurety ambiguous {guarantee with formation := .oralAgreement} = .error (.surety .invalidWriting) ∧
    asSurety {ambiguous with journal := [pay "поручитель" (t 21) parent 700 (.surety ref.agreement)]} guarantee 22 =
      .ok (debt parent 1300) ∧
    onDay (usingForm joint {ref,facts := originalForm}) 16 = .ok (.form .invalid,.originalOnly,none,false) ∧
    onDay notarized 16 = .ok (.transferred,.solidary,some (t 14 10),false) ∧
    publicity notarized 17 = .ok .protectedThirdParty ∧ publicity notarized 18 = .ok .registered ∧
    onDay (usingForm (file (terms .three)) threeForm) 16 = .ok (.form .invalid,.originalOnly,none,false) ∧
    onDay (usingForm (file (terms .three)) {threeForm with instrumentParties := fun _ => none}) 16 =
      .error (.form .formEvidence) ∧
    onDay (usingForm (file (terms .three)) {threeForm with instrumentParties := fun _ => some [dealer,parent,fund]}) 16 =
      .ok (.transferred,.replacement,some (t 14 10),false) := by repeat' first | apply And.intro | rfl

private def natural : Obligation String String := ⟨dealer,fund,.perform "передать десять шин"⟩
private def underlying (f : F) (o : Obligation String String) := do
  let d ← f.agreement.decide f.facts (t 20) (t 25)
  f.agreement.duties d o
private def inherited : ClaimTransfer.Entry String (ClaimTransfer.Posting String String String) :=
  ⟨asset,"платёж из выписки",t 21,.paidForDebtor ⟨parent,fund,rub,1200,false⟩⟩
private def oldBook := {book with history := {book.history with payments := inherited :: book.history.payments}}
private def carried := {joint with debt := ((Source.fromAssignee oldBook asset (t 8) (t 25) (t 25)).toOption).get (by decide)}
example :
    underlying joint natural = .ok (some natural,some {natural with debtor := parent}) ∧
    underlying ambiguous natural = .ok (some natural,none) ∧
    underlying replaced {natural with content := .refrain "публиковать чертёж"} =
      .ok (none,some ⟨parent,fund,.refrain "публиковать чертёж"⟩) ∧
    owing carried 22 = .ok (2800,debt dealer 2800,debt parent 2800) ∧
    inside carried 22 = .error .evidence ∧
    inside {carried with carriedCapacity := fun k => if k == inherited.id then some .principal else none} 22 =
      .ok (1200,0,internalDuty rub 1200,none) ∧
    inside {carried with carriedCapacity := fun k => if k == inherited.id then some (.third dealer) else none} 22 =
      .ok (0,0,none,none) ∧
    owing {paid with journal := [pay "п" (t 21) parent 5000]} 21 = .ok (0,none,none) ∧
    inside {paid with journal := [pay "п" (t 21) parent 5000]} 21 = .ok (4000,0,internalDuty rub 4000,none) := by
  repeat' first | apply And.intro | rfl


private def plea (who : String) (day : Nat) : LimitationPlea String String := ⟨asset,fund,who,t day⟩
private def aged (f : F) (pleas : List (LimitationPlea String String)) : F :=
  {f with pleas,debt := {f.debt with exercise := {f.debt.exercise with firstDayTimeBarred := some 20}}}
private def grounds (basis : Basis String) (day : Nat) : Objection String String := ⟨ref.contract,asset,fund,t day,basis⟩
private def invokes (f : F) (who : String) (g : Objection String String) := f.canInvoke who g (t 22) (t 25)
example :
    owing (aged joint []) 21 = .ok (4000,debt dealer 4000,debt parent 4000) ∧
    owing (aged joint [plea parent 21,plea dealer 22]) 21 = .ok (4000,debt dealer 4000,none) ∧
    owing (aged joint [plea parent 21,plea dealer 22]) 22 = .ok (4000,none,none) ∧
    owing (aged joint [plea dealer 21]) 22 = .ok (4000,none,debt parent 4000) ∧
    owing (aged pre [plea dealer 21]) 22 = .ok (4000,none,debt parent 4000) ∧
    owing (aged pre [plea parent 15,{plea parent 21 with debt := "другой долг"}]) 22 = .ok (4000,none,debt parent 4000) ∧
    owing (aged pre [plea parent 21]) 22 = .ok (4000,none,none) ∧
    invokes joint parent (grounds (.individual dealer) 12) = .ok true ∧
    invokes joint parent (grounds (.individual dealer) 18) = .ok false ∧
    invokes joint dealer (grounds (.individual dealer) 18) = .ok true ∧
    invokes joint parent (grounds .common 18) = .ok true ∧
    invokes replaced dealer (grounds .common 12) = .ok false ∧
    invokes joint parent (grounds .unpaidForAssumption 12) = .ok false ∧
    invokes joint parent (grounds .commercialGift 14) = .ok false := by repeat' first | apply And.intro | rfl

private def counter (holder : String) : ClaimTransfer.Claim String String String :=
  ⟨"встречное требование",fund,holder,rub,1500,true,.ordinary⟩
private def off (f : F) (who : String) (c : ClaimTransfer.Claim String String String) (n := 1500) (effective := true) :=
  f.setoff who c n effective (t 22) (t 25)
example :
    off replaced parent (counter dealer) = .ok ⟨.belongsToAnother,4000,1500⟩ ∧
    off joint parent (counter dealer) = .ok ⟨.belongsToAnother,4000,1500⟩ ∧
    off replaced parent (counter parent) 1500 false = .ok ⟨.ownClaim,4000,1500⟩ ∧
    off replaced parent (counter parent) 1500 true = .ok ⟨.ownClaim,2500,0⟩ ∧
    off joint dealer (counter dealer) 1100 = .ok ⟨.ownClaim,2900,400⟩ ∧
    off replaced dealer (counter dealer) = .ok ⟨.notADebtor,4000,1500⟩ ∧
    off joint parent {(counter parent) with debtor := dealer} = .ok ⟨.notReciprocal,4000,1500⟩ ∧
    off paid parent {(counter parent) with quantity := 6000} 5000 = .ok ⟨.ownClaim,0,3900⟩ := by
  repeat' first | apply And.intro | rfl

private def tyreRef := {ref with contract := "поставка шин",debt := "цена партии",creditor := "поставщик"}
private def tyreTerms (clause : Clause) := {terms .creditorAndIncoming clause with ref := tyreRef}
private def tyreFile (clause : Clause) : F := {
  agreement := tyreTerms clause
  facts := agreed (tyreTerms clause)
  debt := {
    contract := tyreRef.contract
    claim := ⟨tyreRef.debt,dealer,tyreRef.creditor,rub,10000,true,.ordinary⟩
    exercise := {maturity := .fixed ⟨20,20,by decide⟩}
    time := t 1
    through := t 25}
  journal := [⟨tyreRef.debt,"оплата трёх шин",t 22,.external ⟨parent,tyreRef.creditor,rub,3000,.principal⟩⟩]}
private def tyres := tyreFile .ordinary
private def offer : PriceEvidence String String String Nat := {
  contract := tyreRef.contract,debt := tyreRef.debt,currency := rub,
  exchange := ⟨tyreRef.creditor,dealer,10,1000,by decide,by decide,id,id⟩,
  terms := {deadline := fun side => if side == .customer then .agreed (.fixed ⟨20,20,by decide⟩)
                                    else .agreed (.fixed ⟨18,18,by decide⟩)},
  delivered := [⟨tyreRef.debt,"первая поставка",t 17,8⟩,⟨tyreRef.debt,"допоставка",t 24,2⟩]}
private def price (f : F) (e : PriceEvidence String String String Nat) (day : Nat) :=
  (f.priceClaims e (t day) (t 25) true).map (fun x => (x.remaining,x.againstOriginal,x.againstIncoming))
private def priceDuty (who : String) (n : Nat) : Option (Obligation String Nat) :=
  some ⟨who,tyreRef.creditor,.perform n⟩
private def pricePlea : LimitationPlea String String := ⟨tyreRef.debt,tyreRef.creditor,parent,t 21⟩
example :
    price tyres offer 21 = .ok (10000,priceDuty dealer 8000,priceDuty parent 8000) ∧
    price tyres offer 22 = .ok (7000,priceDuty dealer 5000,priceDuty parent 5000) ∧
    price tyres offer 24 = .ok (7000,priceDuty dealer 7000,priceDuty parent 7000) ∧
    price (aged tyres [pricePlea]) offer 22 = .ok (7000,priceDuty dealer 5000,none) ∧
    price (tyreFile .release) offer 22 = .ok (7000,none,priceDuty parent 5000) ∧
    price tyres {offer with delivered := offer.delivered ++ offer.delivered} 22 = price tyres offer 22 ∧
    price tyres {offer with debt := "иной договор"} 22 = .error .wrongDebt := by
  repeat' first | apply And.intro | rfl

end Obligations.DebtAssumptionExamples
