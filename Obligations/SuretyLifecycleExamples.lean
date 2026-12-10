import Obligations.SuretyLifecycle

namespace Obligations.SuretyLifecycleExamples
open Surety Deadline Change Lifecycle Security

private def jan (y d : Nat) (h : 0 < y ∧ 0 < d ∧ d ≤ 31 := by decide) : Date :=
  ⟨y,1,d,by obtain ⟨hy,hd,he⟩ := h; exact ⟨hy,by decide,by decide,hd,he⟩⟩
private def opened := jan 2023 1
private def jan12 := jan 2023 12
private def feb10 : Date := ⟨2023,2,10,by decide⟩
private def due2024 := jan 2024 12
private def old : Conditions := ⟨100000,365,.fixed jan12⟩
private def moreTime : Amendment := {
  effectiveOn := (jan 2023 7).serial
  revised := ⟨100000,730,.fixed feb10⟩}
private def tranche : Tranche := ⟨1,old,some moreTime,none,(jan 2023 11).serial⟩
private def base : Loan Nat String where
  key := 17
  originalDebtor := "заёмщик"
  creditor := "банк"
  terms := {
    id := 71, debtor := "заёмщик", creditor := "банк", surety := "поручитель"
    formation := .writtenAgreement, scope := .specified 17, effectiveFrom := opened.serial}
  opened := opened
  signed := opened
  tranches := [tranche]
  ledger := []

private def actual (debtor : String) (n : Nat) := Money.paymentDuty debtor "банк" id n
private def pair (l : Loan Nat String) (day : Nat) :=
  (l.claims day).map fun o => (o.onDebtor,o.onSurety)
private def replaced (t : Tranche) : Loan Nat String := {base with tranches := [t]}
private def withChange (a : Amendment) := replaced {tranche with change := some a}
private def both (main surety : Nat) := (actual "заёмщик" main, actual "поручитель" surety)

-- Пять дней по старой ставке и пять по новой. Одна дата платежа
-- для капитала и платы за этот период. После отсрочки обязательство
-- заёмщика и требование к поручителю имеют разные суммы.
example :
    pair base (jan12.serial+1) = .ok (both 0 0) ∧
    pair base feb10.serial = .ok (both 100150 0) ∧
    pair base (feb10.serial+1) = .ok (both 100150 100100) ∧
    (base.slice tranche (feb10.serial+1)).map Slice.deadline = .ok ⟨.annual,due2024.serial⟩ ∧
    pair base (due2024.serial+1) = .ok (both 100150 0) := by
  repeat' first | apply And.intro | rfl

private def bounded : Bounds := {maxAnnualBps := some 730, latestDue := some feb10.serial}
example :
    pair (withChange {moreTime with advance := some bounded}) (feb10.serial+1) = .ok (both 100150 100150) ∧
    pair (withChange {moreTime with advance := some {bounded with maxAnnualBps := some 729}})
      (feb10.serial+1) = .ok (both 100150 100100) ∧
    pair (withChange {moreTime with specific := some ⟨feb10.serial+2,moreTime.effectiveOn⟩})
      (feb10.serial+1) = .ok (both 100150 100100) ∧
    pair (withChange {moreTime with specific := some ⟨feb10.serial+2,moreTime.effectiveOn⟩})
      (feb10.serial+2) = .ok (both 100150 100150) := by
  repeat' first | apply And.intro | rfl

private def plain : Tranche := {tranche with initial := {old with annualBps := 0}, change := none}
private def raised : Amendment := {
  effectiveOn := (jan 2023 7).serial
  revised := ⟨180000,0,.fixed jan12⟩
  cappedIncreases := some {principalCeiling := some 150000}}
example :
    pair (replaced {plain with change := some raised}) (jan12.serial+1) = .ok (both 180000 150000) ∧
    pair (replaced {plain with change := some {raised with cappedIncreases := none}})
      (jan12.serial+1) = .ok (both 180000 100000) ∧
    pair (replaced {plain with change := some {raised with revised := ⟨75000,0,.fixed jan12⟩}})
      (jan12.serial+1) = .ok (both 75000 75000) := by
  repeat' first | apply And.intro | rfl

private def short : Amendment := {
  effectiveOn := (jan 2023 2).serial, revised := ⟨100000,0,.fixed (jan 2023 5)⟩}
private def acc : Acceleration := ⟨(jan 2023 2).serial,(jan 2023 5).serial,by decide,true⟩
example :
    pair (replaced {plain with change := some short}) (jan 2023 6).serial = .ok (both 100000 0) ∧
    pair (replaced {plain with acceleration := some acc}) (jan 2023 6).serial =
      .ok (both 100000 100000) ∧
    pair (replaced {plain with acceleration := some acc}) due2024.serial = .ok (both 100000 100000) := by
  repeat' first | apply And.intro | rfl

-- Банк и заёмщик увеличили капитал со 100 000 до 180 000 без согласия поручителя.
-- По общему правилу платёж заёмщика после увеличения сначала закрывает
-- эти 80 000. Платёж до изменения погашал первоначальный заём.
example :
    let amendment := {raised with cappedIncreases := none}
    let l := replaced {plain with change := some amendment}
    let payment : Posting Nat := ⟨some 1,⟨17,jan12.serial,.principal,70000,none⟩⟩
    let earlier := {payment with receipt := {payment.receipt with day := opened.serial + 1}}
    let bySurety := {payment with receipt := {payment.receipt with under := some 71}}
    pair {l with ledger := [payment]} (jan12.serial+1) = .ok (both 110000 100000) ∧
    pair {l with ledger := [earlier]} (jan12.serial+1) = .ok (both 110000 30000) ∧
    pair {l with ledger := [bySurety]} (jan12.serial+1) = .ok (both 110000 30000) := ⟨rfl,rfl,rfl⟩

example :
    let revision := {moreTime with
      effectiveOn := due2024.serial+1, revised := ⟨180000,730,.fixed (jan 2025 1)⟩
      specific := some ⟨due2024.serial+1,due2024.serial+1⟩}
    pair (withChange revision) (due2024.serial+2) = .error .changeAfterExpiry := rfl

private def transfer : Transfer String := {
  successor := "новый заёмщик", effectiveOn := jan12.serial
  notice := some ⟨jan12.serial,jan12.serial+5,by omega⟩}
private def changing (s : Succession String) : Loan Nat String := {base with tranches := [plain], succession := s}
private def transferAt (t : Transfer String) (day : Nat) :=
  ((changing (.debtTransfer t)).claims day).map (fun o => (o.standing,o.onSurety))
example :
    pair (changing (.debtTransfer transfer)) (jan12.serial+1) = .ok (actual "новый заёмщик" 100000,none) ∧
    transferAt transfer (jan12.serial+5) = .ok (.awaitingConsent,none) ∧
    transferAt {transfer with advance := .generalWords} (jan12.serial+6) = .ok (.ended,none) ∧
    transferAt {transfer with advance := .definedClass (· == "новый заёмщик")} (jan12.serial+6) =
      .ok (.continues,actual "поручитель" 100000) ∧
    transferAt {transfer with expressConsent := some ("новый заёмщик",jan12.serial+5)} (jan12.serial+6) =
      .ok (.continues,actual "поручитель" 100000) ∧
    transferAt {transfer with expressConsent := some ("новый заёмщик",jan12.serial+6)} (jan12.serial+6) =
      .ok (.ended,none) := by
  repeat' first | apply And.intro | rfl

example :
    pair (changing (.reorganization jan12.serial "правопреемник")) (jan12.serial+1) =
      .ok (actual "правопреемник" 100000, actual "поручитель" 100000) ∧
    pair (changing (.death jan12.serial ⟨"наследник",40000,0⟩ true)) (jan12.serial+1) =
      .ok (actual "наследник" 40000, actual "поручитель" 100000) ∧
    pair (changing (.death jan12.serial ⟨"наследник",40000,0⟩ false)) (jan12.serial+1) =
      .ok (none,none) := by repeat' first | apply And.intro | rfl

private def offer : Refusal String :=
  ⟨"поручитель","банк",jan12.serial,jan12.serial+1,.money 100000 100000,true,none⟩
private def rejection (r : Refusal String) : Loan Nat String := {base with tranches := [plain], refusals := [r]}
example :
    pair (rejection offer) (jan12.serial+1) = .ok (both 100000 0) ∧
    pair (rejection {offer with provider := "заёмщик"}) (jan12.serial+1) = .ok (both 100000 0) ∧
    pair (rejection {offer with content := .money 50000 50000}) (jan12.serial+1) = .ok (both 100000 100000) ∧
    pair (rejection {offer with content := .money 50000 100000}) (jan12.serial+1) = .ok (both 100000 100000) ∧
    pair (rejection {offer with content := .proposedCompensation}) (jan12.serial+1) = .ok (both 100000 100000) ∧
    pair (rejection {offer with content := .proposedNewMethod}) (jan12.serial+1) = .ok (both 100000 100000) ∧
    ({offer with content := .inKind false}).ends "заёмщик" "банк" "поручитель" 1 (jan12.serial+1) = true ∧
    ({offer with content := .inKind true}).ends "заёмщик" "банк" "поручитель" 1 (jan12.serial+1) = false := by
  repeat' first | apply And.intro | rfl

example :
    let duty : Obligation String String := ⟨"заёмщик","банк",.perform "ремонт помещения"⟩
    let tender := {offer with content := .inKind false}
    tender.endsInKind duty "ремонт помещения" "поручитель" 1 (jan12.serial+1) = true ∧
    tender.endsInKind duty "передача оборудования" "поручитель" 1 (jan12.serial+1) = false ∧
    ({tender with content := .inKind true}).endsInKind duty "ремонт помещения" "поручитель" 1 (jan12.serial+1) =
      false := ⟨rfl,rfl,rfl⟩

private def filing (b : Band) : Submission Nat String :=
  ⟨17,71,"банк","поручитель",1,.principal,b,due2024.serial,.ordinary .court,none⟩
private def preserved (files : List (Submission Nat String)) : Loan Nat String :=
  {base with tranches := [plain], filings := files}
private def assessed (l : Loan Nat String) (day : Nat) := (l.claims day).map fun r => (r.onSurety,r.unresolved)
private def partialClaim := filing ⟨0,40000⟩

example :
    assessed (preserved [partialClaim,partialClaim,filing ⟨30000,60000⟩]) (due2024.serial+1) =
      .ok (actual "поручитель" 60000,0) ∧
    assessed (preserved [{partialClaim with respondent := "заёмщик"}]) (due2024.serial+1) = .ok (none,0) ∧
    assessed (preserved [{partialClaim with procedure := .ordinary .mandatoryPretrialClaim}]) (due2024.serial+1) =
      .ok (none,0) ∧
    assessed (preserved [{partialClaim with procedure := .ordinary .suretyInsolvencyRegister}]) (due2024.serial+1) =
      .ok (actual "поручитель" 40000,0) ∧
    assessed (preserved [{partialClaim with filedOn := due2024.serial+1}]) (due2024.serial+1) = .ok (none,0) := by
  repeat' first | apply And.intro | rfl

private def order : OrderHistory :=
  ⟨true,40000,some due2024.serial,(.cancelledOnObjections (due2024.serial+2) (some (due2024.serial+8)))⟩
private def byOrder (h : OrderHistory) := preserved [{partialClaim with procedure := .paymentOrder h}]
example :
    assessed (byOrder order) (due2024.serial+1) = .ok (actual "поручитель" 40000,0) ∧
    assessed (byOrder order) (due2024.serial+3) = .ok (none,40000) ∧
    assessed (byOrder order) (due2024.serial+8) = .ok (actual "поручитель" 40000,0) ∧
    assessed (byOrder {order with totalRubles := 500001}) (due2024.serial+8) = .ok (none,40000) := by
  repeat' first | apply And.intro | rfl

example :
    let leapDay : Date := ⟨2024,2,29,by decide⟩
    let feb28 : Date := ⟨2025,2,28,by decide⟩
    leapDay.afterYears 1 = feb28.serial ∧
    window {} (jan 2023 1) .undeterminedOrOnDemand .untilActualPayment =
      ⟨.biennial,(jan 2025 1).serial⟩ ∧
    window {} (jan 2023 20) (.dated jan12) .absent = ⟨.annualAfterSigning,(jan 2024 20).serial⟩ ∧
    window ⟨[due2024.serial,due2024.serial+1]⟩ opened (.dated jan12) .absent = ⟨.annual,due2024.serial+2⟩ ∧
    window {} opened (.dated jan12) (.fixed (jan 2025 8)) = ⟨.fixed,(jan 2025 8).serial⟩ := by
  repeat' first | apply And.intro | rfl

-- Два взноса по одному договору. В исходном журнале один платёж заёмщика
-- и одна выплата поручителя. Каждая сумма отнесена к первому взносу.
private def second : Tranche := ⟨2,⟨70000,0,.fixed feb10⟩,none,none,feb10.serial⟩
private def book : RecoveryFile Nat String where
  loan := ⟨17,"заёмщик","банк",opened.serial,170000,
    [⟨jan12.serial,100000⟩,⟨feb10.serial,70000⟩],by decide,[⟨jan12.serial+2,10000⟩]⟩
  terms := {base.terms with totalPaymentLimit := some 110000}
  journal := [⟨17,jan12.serial+3,.principal,5000,some 71⟩]
private def imported := fromFile book opened opened [plain,second]
  (fun index => if index = 0 then [(1,10000)] else [(1,5000)])

example :
    (fromFile book opened opened [plain,second]).map (·.key) = .error .allocationRequired ∧
    (imported.bind (fun l => pair l (feb10.serial+1))) = .ok (both 155000 105000) ∧
    (imported.bind (fun l => pair l (due2024.serial+1))) = .ok (both 155000 70000) ∧
    (imported.bind (fun l => pair {l with filings := [partialClaim]} (due2024.serial+1))) =
      .ok (both 155000 95000) ∧
    (imported.bind (fun l => pair {l with filings := [{partialClaim with filedOn := jan12.serial+1}]}
      (due2024.serial+1))) = .ok (both 155000 95000) ∧
    (imported.bind (fun l => pair {l with filings := [filing ⟨15000,55000⟩]}
      (due2024.serial+1))) = .ok (both 155000 105000) ∧
    (imported.bind (fun l => pair {l with filings := [{partialClaim with tranche := 2}]} (due2024.serial+1))) =
      .ok (both 155000 70000) := by repeat' first | apply And.intro | rfl

-- Для открытого срока фактическая дата исполнения после востребования
-- известна, но начало двухлетнего срока связано с выдачей поручительства.
example :
    let callable := {plain with initial := ⟨100000,0,.openTerm (some feb10)⟩}
    pair (replaced callable) (jan 2025 1).serial = .ok (both 100000 100000) ∧
    pair (replaced callable) ((jan 2025 1).serial+1) = .ok (both 100000 0) ∧
    pair (replaced {plain with initial := ⟨100000,0,.openTerm none⟩}) (feb10.serial+1) = .ok (both 0 0) := by
  repeat' first | apply And.intro | rfl

-- Иск на капитал не продлевает поручительство за уже начисленные проценты
-- автоматически. Платёж процентов из журнала учитывается отдельно.
example :
    let principal := filing (.all 100000)
    let use := {principal with component := .interest, portion := .all 60}
    let later : Posting Nat := ⟨some 1,⟨17,due2024.serial+1,.interest,20,none⟩⟩
    let l := {base with filings := [principal,use], ledger := [later]}
    let bySurety := {later with receipt := {later.receipt with under := some 71}}
    let prepaid := {later with receipt := {later.receipt with day := opened.serial+8}}
    pair l (due2024.serial+1) = .ok (both 100130 100060) ∧
    pair {l with ledger := [bySurety]} (due2024.serial+1) = .ok (both 100130 100040) ∧
    pair {l with ledger := [prepaid]} (due2024.serial+1) = .error .interestAllocationRequired := ⟨rfl,rfl,rfl⟩

-- Одной обязательной претензии до ликвидации достаточно для п. 1.
-- После истечения годичного срока важна часть, которую охватывает также
-- своевременный иск к поручителю. Суммы двух обращений могут не совпадать.
example :
    let cut : Moment := ⟨jan12.serial+8,2⟩
    let letter := {partialClaim with
      filedOn := cut.day, withinDay := some 1
      procedure := .ordinary .mandatoryPretrialClaim}
    let lawsuit := filing ⟨20000,65000⟩
    let closed := fun files => {preserved files with endEvent := .debtorLiquidated cut}
    pair (closed [letter]) (cut.day+1) = .ok (none,actual "поручитель" 40000) ∧
    pair (closed [letter]) (due2024.serial+1) = .ok (none,none) ∧
    pair (closed [letter,lawsuit]) (due2024.serial+1) = .ok (none,actual "поручитель" 20000) ∧
    pair (closed [letter,filing ⟨40000,80000⟩]) (due2024.serial+1) = .ok (none,none) ∧
    assessed (closed [{letter with withinDay := none},lawsuit]) (due2024.serial+1) = .ok (none,20000) := by
  repeat' first | apply And.intro | rfl

end Obligations.SuretyLifecycleExamples
