import Obligations.GuaranteeVariation

namespace Obligations.GuaranteePresentationExamples
open IndependentGuarantee Presentation Variation

private def t (day hour : Nat) : Moment := ⟨day,hour⟩
private def rub : Subject String := .money "RUB"
private def payCopy : Annex String := ⟨"платёжное поручение",.copy,some true,[]⟩
private def calculation : Annex String := ⟨"расчёт",.original,some true,["непоставка"]⟩
def policy : Policy String := {
  required := [⟨"платёжное поручение",none⟩,⟨"расчёт",none⟩]}
private def letter : Packet String String := {
  guarantee := "Г", demand := "Т", fromParty := "покупатель", toParty := "банк", channel := .post
  sent := t 20 17, delivery := .received (t 23 10), annexes := [payCopy,calculation]}
def claim : Filing String String := {
  main := letter, form := .signedPaper, subject := rub, requested := 100000, ground := "непоставка"}
def file (p := policy) (sub := claim) : File String String := {
  original := {
    id := "Г", issuerKind := .bank, writing := ⟨.paper,true,some "банк"⟩, issueDate := some 1
    principal := some "поставщик", beneficiary := some "покупатель", guarantor := some "банк"
    secured := some "возврат аванса", subject := rub, quantity := some (.fixed 100000)
    validity := some ⟨.dispatch,.dated 20⟩, callEvent := some "непоставка", presentation := p}
  caseData := {sentOn := some 2,filings := some [sub]}}
private def checked (f : File String String) (whenAt := t 26 18) := f.filingStatus "Т" whenAt
private def amount (f : File String String) (whenAt := t 26 18) := f.claimFiling "Т" whenAt
private def bank (who : String) (n : Nat) := Money.paymentDuty "банк" who (Transfer.mk rub) n
private def received := {policy with deadline := .receipt}

example :
    checked (file policy) (t 20 16) = .ok .notSent ∧
    checked (file policy) (t 20 18) = .ok (.inTransit (some (t 20 17))) ∧
    amount (file policy) (t 23 9) = .ok none ∧
    checked (file policy) (t 23 10) = .ok (.complete (t 20 17) (t 23 10)) ∧
    amount (file policy) (t 23 10) = .ok (bank "покупатель" 100000) ∧
    checked (file received) (t 20 18) = .ok (.inTransit none) ∧
    checked (file received) (t 21 8) = .ok .outsidePeriod ∧
    amount (file received) = .ok none ∧
    checked (file {policy with lastOrdinal := some 16}) = .ok .outsidePeriod ∧
    checked (file {policy with lastOrdinal := some 17}) = .ok (.complete (t 20 17) (t 23 10)) := by
  repeat' first | apply And.intro | rfl

example :
    let oral := {claim with form := .oral}
    let noGround := {claim with main := {letter with annexes := [payCopy,{calculation with stated := []}]}}
    let absent := {claim with main := {letter with annexes := [calculation]}}
    let strict := {policy with required := [⟨"платёжное поручение",some [.original,.certifiedCopy]⟩]}
    checked (file policy oral) = .ok (.defective .writing) ∧
    checked (file policy noGround) = .ok (.defective .ground) ∧
    amount (file policy {noGround with bodyStates := ["непоставка"]}) = .ok (bank "покупатель" 100000) ∧
    checked (file policy absent) = .ok (.defective (.missing "платёжное поручение")) ∧
    checked (file policy {claim with main := {letter with toParty := "поставщик"}}) = .ok (.defective .wrongParties) ∧
    checked (file policy {claim with ground := "иной случай",bodyStates := ["иной случай"]}) =
      .ok (.defective .differentEvent) ∧
    checked (file strict) = .ok (.defective (.missing "платёжное поручение")) ∧
    amount (file strict {claim with main := {letter with annexes := [{payCopy with form := .certifiedCopy},calculation]}}) =
      .ok (bank "покупатель" 100000) ∧
    checked (file policy {absent with main := {absent.main with inventoryKnown := false}}) =
      .error (.source (.presentation .inventory)) := by repeat' first | apply And.intro | rfl

def separate (day : Nat) : Filing String String :=
  {claim with
    main := {letter with sent := t 18 11, delivery := .received (t 19 9),annexes := [payCopy]}
    additions := [{letter with sent := t day 16,delivery := .received (t 23 14),annexes := [calculation]}]}
private def linked := {policy with supplements := .linked}

example :
    let whole := separate 20
    let another := {whole with additions := whole.additions.map (fun a => {a with demand := "чужое требование"})}
    checked (file linked whole) = .ok (.complete (t 20 16) (t 23 14)) ∧
    checked (file linked (separate 21)) = .ok .outsidePeriod ∧
    amount (file {linked with deadline := .receipt} whole) = .ok none ∧
    checked (file {policy with supplements := .together} whole) = .ok (.defective .ground) ∧
    checked (file policy whole) = .error (.source (.presentation .supplementScope)) ∧
    checked (file linked another) = .ok (.defective .ground) ∧
    checked (file linked {claim with additions := whole.additions}) = .ok (.complete (t 20 17) (t 23 10)) := by
  repeat' first | apply And.intro | rfl

example :
    let mail := {claim with main := {letter with delivery := .unproved}}
    let portal := Channel.electronic "портал банка"
    let p := {policy with channels := some [portal]}
    let electronic := {claim with form := .authenticatedElectronic, main :=
      {letter with channel := portal, dispatchCounts := true,delivery := .deemed (t 20 18)}}
    checked (file policy mail) = .ok (.receiptUnproved (some (t 20 17))) ∧
    checked (file received mail) = .ok (.receiptUnproved none) ∧
    amount (file policy mail) = .error (.source (.presentation .delivery)) ∧
    checked (file p) = .ok (.defective .wrongChannel) ∧
    checked (file p electronic) = .ok (.complete (t 20 17) (t 20 18)) ∧
    checked (file p {electronic with main := {electronic.main with dispatchCounts := false}}) =
      .error (.source (.presentation .channelEffect)) ∧
    checked (file policy {claim with main := {letter with delivery := .received (t 19 9)}}) =
      .error (.source (.presentation .chronology)) := by repeat' first | apply And.intro | rfl

-- Правило о нерабочем последнем дне берётся из главы 2.
example :
    let first := file received {claim with main := {letter with delivery := .received (t 22 10)}}
    let moved := {first with caseData := {first.caseData with calendar := ⟨[20,21]⟩}}
    amount first = .ok none ∧
    checked moved = .ok (.complete (t 22 10) (t 22 10)) ∧ amount moved = .ok (bank "покупатель" 100000) := by
  repeat' first | apply And.intro | rfl

-- Требование уже сдано на почту, когда право переходит фонду.
-- В деле учтена фактическая выплата новому бенефициару.
def assigned : File String String :=
  let early := {claim with main := {letter with sent := t 18 16}}
  let f := file policy early
  let move : Cession.Move String String := ⟨"возврат аванса","поставщик","покупатель","фонд",t 19 10⟩
  let transfer : Cession.Deal String String := {id := "У",instrument := "Г",fromParty := "покупатель",toParty := "фонд"}
  {f with
    original := {f.original with assignment := .withoutConsent}
    events := [⟨t 19 10,.assignment transfer⟩]
    mainHistory := {moves := [move],completeThrough := some (t 30 18)}
    caseData := {f.caseData with receipts := [⟨"Г","Т","банк","фонд",rub,24,30000⟩]}}

example :
    let p : Presented String String := ⟨claim.demandAt (t 18 16),16⟩
    let mandate : Recourse String String := {demands := [p]}
    amount assigned (t 22 12) = .ok none ∧
    amount assigned (t 23 10) = .ok (bank "фонд" 100000) ∧
    amount assigned (t 26 12) = .ok (bank "фонд" 70000) ∧
    (assigned.recovery mandate (t 26 12)).map (fun r => r.regular) = .ok 30000 ∧
    assigned.claim ⟨{p.demand with requested := 99000},16⟩ (t 26 12) =
      .error (.source (.presentation .recordMismatch)) := by repeat' first | apply And.intro | rfl

example :
    let f := file policy
    let cash : Receipt String String := ⟨"Г","Т","банк","покупатель",rub,23,30000⟩
    let book := fun hour => {f with caseData := {f.caseData with receipts := [cash], paymentOrder := fun _ => some hour}}
    let mandate : Recourse String String := {demands := [⟨claim.demandAt (t 20 17),17⟩]}
    ((book 9).recovery mandate (t 25 18)).map (fun r => r.regular) = .ok 0 ∧
    ((book 11).recovery mandate (t 25 18)).map (fun r => r.regular) = .ok 30000 ∧
    checked {f with caseData := {f.caseData with filings := some []}} = .error (.source (.presentation .recordMissing)) ∧
    checked {f with caseData := {f.caseData with filings := some [claim,claim]}} =
      .error (.source (.presentation .duplicate)) := by repeat' first | apply And.intro | rfl

example :
    let whole := separate 20
    let earlierPart := {whole with additions := whole.additions.map fun a =>
      {a with sent := t 17 16,delivery := .received (t 18 9)}}
    whole.requestArrival (.atMoment (t 19 9)) = .ok (.atTime (t 19 9)) ∧
    checked (file linked earlierPart) = .ok (.complete (t 18 11) (t 19 9)) := ⟨rfl,rfl⟩

-- Уступка за время пересылки может менять состав лиц при оговорке о получении.
example :
    let early := {claim with main := {letter with sent := t 18 16,delivery := .received (t 20 10)}}
    let changed := {assigned with
      original := {assigned.original with presentation := received}
      caseData := {assigned.caseData with filings := some [early]}}
    let late := {early with main := {early.main with delivery := .received (t 23 10)}}
    checked changed = .error (.source (.presentation .holderDuringTransit)) ∧
    amount changed = .error (.source (.presentation .holderDuringTransit)) ∧
    checked {changed with caseData := {changed.caseData with filings := some [late]}} = .ok .outsidePeriod := by
  repeat' first | apply And.intro | rfl

-- Оба письма пришли после изменения, но первое было предъявлено до него.
example :
    let old := {claim with requested := 140000,main := {letter with sent := t 18 16}}
    let next := {claim with requested := 140000,main := {letter with demand := "Новое"}}
    let f := file policy old
    let message : Message String String := ⟨"Г","банк","покупатель",t 18 11,.paper,none,true,true⟩
    let change : Delivered String String :=
      ⟨t 19 12,.notice ⟨"А",.amount (.fixed 150000),message,.reserved,.laterDemands⟩⟩
    let revised := {f with
      original := {f.original with reservedPowers := [{scope := .changeAmount}]}
      events := [change],caseData := {f.caseData with filings := some [old,next]}}
    revised.claimFiling "Т" (t 23 10) = .ok (bank "покупатель" 100000) ∧
    revised.claimFiling "Новое" (t 23 10) = .ok (bank "покупатель" 140000) := ⟨rfl,rfl⟩

private def withOffset (day : Nat) : Option (List (Nat × Nat) × Except Error (Option (Obligation String (Transfer String)))) := do
  let f := file policy
  let s ← (f.stateAt (t day 18)).toOption
  let active : Independence.Active String String := ⟨"К","банк","покупатель","RUB",2,3,20000,none,[]⟩
  let message : Independence.Declaration String String := ⟨"З","Г","Т","К","банк","покупатель",20000,24,.received 25⟩
  let z : Independence.Offset String String := ⟨active,message,23,none,false⟩
  let c ← (z.caseAt s.initial f.caseData (claim.demandAt (t 20 17)) day).toOption
  return (c.offsets.map (fun e => (e.receipt.day,e.mark.knownOn)),
    amount {f with caseData := c} (t day 18))

example : withOffset 24 = some ([],.ok (bank "покупатель" 100000)) ∧
    withOffset 25 = some ([(23,25)],.ok (bank "покупатель" 80000)) := ⟨rfl,rfl⟩

end Obligations.GuaranteePresentationExamples
