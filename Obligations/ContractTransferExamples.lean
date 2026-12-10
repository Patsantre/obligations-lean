import Obligations.ContractPosition

namespace Obligations.ContractTransferExamples
open ContractTransfer
open Surety (Moment)

private def t (day : Nat) (hour := 12) : Moment := ⟨day,hour⟩
private def old := "прежний подрядчик"
private def next := "новый подрядчик"
private def client := "заказчик"
private def works := "работы"
private def price := "цена"
private def ref : DebtAssumption.Ref String String :=
  ⟨"подряд","подряд","замена стороны","1",client,old,next⟩
private def due : ClaimTransfer.ExerciseTerms := {maturity := .fixed ⟨20,20,by decide⟩}
private abbrev C := Case String String String
private def line : Credit String String String := {origin := {
  claim := ⟨price,client,old,"рубль",10000,true,.ordinary⟩,contract := ref.contract,
  category := "оплата работ",arose := t 1,available := t 1,exercise := due}}
private def work : Duty String String String := {source := {
  contract := ref.contract,claim := ⟨works,old,client,"секция",10,false,.ordinary⟩,
  exercise := due,time := t 1,through := t 30}}
private def receive (id : String) (day : Nat) (who : String) (n : Nat) :=
  ClaimTransfer.Entry.mk price id (t day)
    (ClaimTransfer.Posting.pay (Key := String) ⟨client,who,"рубль",n,false⟩)
private def complete (day : Nat) (who : String) (n : Nat) :=
  ClaimTransfer.Entry.mk works (toString day) (t day)
    (DebtAssumption.Posting.external (Key := String) ⟨who,client,"секция",n,.principal⟩)
private def basic : C := {
  source := ⟨ref.contract,old,client,t 30,[line],[work],[]⟩
  agreement := ⟨ref,.three,⟨true,true,true⟩,.ordinary,none⟩
  facts := {completeThrough := t 30,assents := [⟨ref,old,t 8⟩,⟨ref,next,t 9⟩,⟨ref,client,t 10⟩]}
  history := {register := ⟨t 30,[],[]⟩}}
private def signedNotice : ClaimTransfer.Notice String String := {
  deal := ref.agreement,right := price,sender := old,addressedTo := client,namedCreditor := next,
  identifiesScope := true,form := .authenticatedElectronic,sent := t 10,delivery := .received (t 10)}
def construction : C := {basic with
  history := {basic.history with
    notices := [signedNotice]
    payments := [receive "аванс" 7 old 3000,receive "второй взнос" 15 next 2000]}
  performance := [complete 6 old 4,complete 14 next 2]}

private def position (c : C) (day : Nat) := do
  let s ← c.statement (t day) (t 30)
  let some p := s.credits.head? | throw Issue.inventory
  let some w := s.duties.head? | throw Issue.inventory
  return (s.decision.status,p.holder,p.remaining,w.mode,w.remaining)

example :
    position construction 8 = .ok (.pending .notAgreed,some old,7000,some .originalOnly,6) ∧
    position construction 10 = .ok (.replaced,some next,7000,some .replacement,6) ∧
    position construction 20 = .ok (.replaced,some next,5000,some .replacement,4) := by
  repeat' first | apply And.intro | rfl

private def obligationsAt (c : C) (day : Nat) := do
  let s ← c.statement (t day) (t 30)
  let some p := s.credits.head? | throw Issue.inventory
  let some w := s.duties.head? | throw Issue.inventory
  return (p.installment,w.againstOriginal,w.againstIncoming)

example :
    obligationsAt construction 19 = .ok (none,none,none) ∧
    obligationsAt construction 20 =
      .ok (some ⟨client,next,.perform ("рубль",5000)⟩,none,some ⟨next,client,.perform ("секция",4)⟩) := by
  constructor <;> rfl

private def invalid (term : String) : C := {basic with invalid := [⟨ref,term,t 18⟩]}

private def finished := {construction with performance := construction.performance ++ [complete 21 next 4]}
private def priceSuit (c : C) (qty day : Nat) := c.priceUnder328 price works 1000 qty (t day) (t 30)
example :
    priceSuit construction 1000 19 = .ok .notYetDue ∧
    priceSuit construction 1000 20 = .ok (.passes328 ⟨client,next,.perform ("рубль",1000)⟩) ∧
    priceSuit construction 1001 20 = .ok .ownPerformanceMissing ∧
    priceSuit finished 5000 21 = .ok (.passes328 ⟨client,next,.perform ("рубль",5000)⟩) := by
  repeat' first | apply And.intro | rfl

private def kept (term : String) : C := {(invalid term) with
  severability := some ⟨ref,[term],.decided true (t 22)⟩}

example :
    position (invalid works) 20 = .ok (.invalid,some old,10000,some .originalOnly,10) ∧
    position (kept works) 20 = .ok (.severed,some next,10000,some .originalOnly,10) ∧
    position (kept price) 20 = .ok (.severed,some old,10000,some .replacement,10) ∧
    ((kept price).assess (t 20) (t 20)) = .error .severabilityEvidence ∧
    ((invalid price).assess (t 12) (t 12)).map Decision.status = .ok .replaced := by
  repeat' first | apply And.intro | rfl

-- Должник фактически получил подлинное указание прежнего кредитора.
-- Признание недействительным всего соглашения само по себе не отменяет
-- погашения платежом указанному им получателю.
private def reliance := {construction with invalid := (invalid works).invalid,performance := []}
example : position reliance 20 = .ok (.invalid,some old,5000,some .originalOnly,10) := rfl

private def futureLine := {line with origin := {line.origin with arose := t 16,available := t 16}}
private def futureCase := {basic with source := {basic.source with credits := [futureLine]}}
private def two := {basic with agreement := {basic.agreement with signers := .debtors}}
example :
    position futureCase 11 = .ok (.replaced,none,0,some .replacement,10) ∧
    position futureCase 16 = .ok (.replaced,some next,10000,some .replacement,10) ∧
    position two 20 = .ok (.invalid,some old,10000,some .originalOnly,10) ∧
    position {basic with history := {basic.history with payments := [receive "уплачено" 5 old 10000]}} 20 =
      .ok (.replaced,none,0,some .replacement,10) ∧
    (position {basic with source := {basic.source with credits := [line,line]}} 20) = .error .inventory ∧
    (position {basic with source := {basic.source with completeThrough := t 15}} 20) = .error .incomplete := by
  repeat' first | apply And.intro | rfl

private def tenancy : C := Id.run do
  let r : DebtAssumption.Ref String String :=
    ⟨"аренда","аренда","перенаём","1","арендодатель","первый арендатор","второй арендатор"⟩
  let rent := fun id use => ({
    source := {contract := r.contract,claim := ⟨id,r.original,r.creditor,"рубль",1000,true,.ordinary⟩,
               exercise := due,time := use,through := t 30},useReceived := some use} : Duty _ _ _)
  let debit : Power String String := ⟨"списание",r.creditor,r.original,.directDebit "поздний взнос",t 1,none⟩
  return {
    source := ⟨r.contract,r.original,r.creditor,t 30,[],[rent "ранний взнос" (t 5),rent "поздний взнос" (t 12)],[debit]⟩
    agreement := ⟨r,.debtors,⟨true,true,true⟩,.ordinary,none⟩
    facts := {completeThrough := t 30,assents := [⟨r,r.original,t 8⟩,⟨r,r.incoming,t 9⟩]}
    history := {register := ⟨t 30,[],[]⟩}
    lease := some ⟨r,"специальный закон",.decided true (t 15),t 10⟩}

private def consent (c : C) (day : Nat) : C := Id.run do
  let r := c.agreement.ref
  let m := DebtAssumption.Message.mk r .consentToThisDeal r.creditor r.original (t day) (.received (t day)) (t day)
  return {c with facts := {c.facts with messages := [m]}}
private def rentReport (c : C) := (c.statement (t 20) (t 30)).map (fun s =>
  (s.decision.disposition,s.duties.map (fun x => (x.mode,x.remaining)),s.powers.map Power.against))
private def rentPayment : C := {tenancy with performance := [
  ⟨"ранний взнос","оплата",t 17,.external ⟨tenancy.agreement.ref.original,tenancy.agreement.ref.creditor,"рубль",600,.principal⟩⟩]}

example :
    rentReport (consent tenancy 15) =
      .ok (some (t 10),[(some .solidary,1000),(some .replacement,1000)],["второй арендатор"]) ∧
    rentReport (consent tenancy 9) =
      .ok (some (t 9),[(some .replacement,1000),(some .replacement,1000)],["второй арендатор"]) ∧
    rentReport rentPayment =
      .ok (some (t 10),[(some .solidary,400),(some .replacement,1000)],["второй арендатор"]) ∧
    rentReport {tenancy with retainedRent := ["ранний взнос"]} =
      .ok (some (t 10),[(some .originalOnly,1000),(some .replacement,1000)],["второй арендатор"]) ∧
    (tenancy.assess (t 12) (t 12)) = .error .consentEvidence := by
  repeat' first | apply And.intro | rfl

end Obligations.ContractTransferExamples
