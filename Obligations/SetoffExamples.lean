import Obligations.Setoff
import Obligations.DelayMoney
import Obligations.Accord

namespace Obligations.SetoffExamples
open Setoff Discharge
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
private def t (d : Nat) (order := 0) : Moment := ⟨d,order⟩
private def yes := Evidence.decided true (t 1)
private def no := Evidence.decided false (t 1)

private def price : Security.Installments String String :=
  ⟨"оплата работ","заказчик","подрядчик",1,120000,[⟨10,120000⟩],by decide,[⟨16,30000⟩]⟩
private def advance : Security.Installments String String :=
  ⟨"возврат аванса","подрядчик","заказчик",2,70000,[⟨14,70000⟩],by decide,[]⟩
private def duty (contract : String) (d : Security.Installments String String) (late : Nat) : Duty String String :=
  ⟨{schedule := Delay.Schedule.ofInstallments contract "просрочка" d late (t 40)},true⟩
private def contract := "договор подряда"
private def counter := "другой договор"
private def book : Book String String := {duties := [duty contract price 11,duty counter advance 15]}
private def n : Notice String := {
  id := "заявление заказчика",active := Claim.ofInstallments counter "рубль" advance,
  passive := Claim.ofInstallments contract "рубль" price,declarant := price.debtor,recipient := price.creditor,
  delivery := .received 18}
private def position (ns : List (Notice String)) (cut asOf : Moment) (b := book) := do
  let r ← evaluate b ns asOf
  let active ← r.book.remaining n.active.target cut asOf
  let passive ← r.book.remaining n.passive.target cut asOf
  return (active,passive,r.applied n.id)
private def atDay (x : Notice String) (day seen : Nat) := position [x] (t day 24) (t seen 24)
private def early := {n with delivery := .deemedDelivered 8}
private def paidActive : Book String String := {book with duties := [
  duty contract price 11,duty counter {advance with payments := [⟨17,50000⟩]} 15]}

example :
    atDay n 14 17 = .ok (70000,120000,0) ∧ atDay n 17 17 = .ok (70000,90000,0) ∧
    atDay n 13 18 = .ok (70000,120000,70000) ∧ atDay n 14 18 = .ok (0,50000,70000) ∧
    atDay n 18 18 = .ok (0,20000,70000) ∧ position [n,n] (t 18) (t 20) = .ok (0,20000,70000) ∧
    atDay {n with delivery := .undelivered} 18 20 = .ok (70000,90000,0) ∧
    atDay early 13 13 = .ok (70000,120000,0) ∧ atDay early 14 14 = .ok (0,50000,70000) ∧
    position [n] (t 18) (t 20) paidActive = .ok (0,70000,20000) ∧
    position [n] (t 14) (t 20) paidActive = .ok (50000,100000,20000) ∧
    atDay {n with limit := some 25000} 18 18 = .ok (45000,65000,25000) := by
  repeat' first | apply And.intro | rfl

private def rates : Damages.DefaultInterest.Rates String := {
  depositsFrom := 1,keyFrom := 2,ruble := "рубль",year := fun _ => .common,
  deposits := fun _ _ _ => none,keyRate := fun _ => some 3650}
private def account := Damages.DefaultInterest.ofInstallments contract "просрочка" "рубль" "ЦФО" price 11 (t 40) rates (fun _ => .liable)
private def charge (day seen : Nat) := do
  let r ← (evaluate book [n] (t seen 24)).mapError Damages.DefaultInterest.Issue.damages
  let h ← (r.book.history n.passive.target (t day 24) (t seen 24)).mapError Damages.DefaultInterest.Issue.damages
  let ledger ← h.bindAccount account
  return (← ledger.accrued (t day 24) (t seen 24)).amount
private def interestRefund (paidForPeriod : Nat) := do
  let original := (← charge 17 17)-(← charge 13 17)
  let corrected := (← charge 17 18)-(← charge 13 18)
  return min paidForPeriod original - min paidForPeriod corrected
example :
    charge 17 17 = .ok 810 ∧ charge 17 18 = .ok 530 ∧
    interestRefund 450 = .ok 280 ∧ interestRefund 150 = .ok 0 := by
  repeat' first | apply And.intro | rfl

private def bans := [Prohibition.contract "п. 12" yes]
private def withProtected (k : Protected) := {n with passive := {n.passive with protection := k}}
private def free (x : Notice String) := atDay x 18 20
example :
    free {n with declarant := "другая организация"} = .ok (70000,90000,0) ∧
    free {n with recipient := "другой адресат"} = .ok (70000,90000,0) ∧
    free {n with validDeclaration := no} = .ok (70000,90000,0) ∧
    free {n with active := {n.active with limitationExpired := yes}} = .ok (70000,90000,0) ∧
    free {n with passive := {n.passive with limitationExpired := yes}} = .ok (0,20000,70000) ∧
    free (withProtected .lifeOrHealth) = .ok (70000,90000,0) ∧
    free (withProtected .lifetimeMaintenance) = .ok (70000,90000,0) ∧
    free (withProtected .alimony) = .ok (70000,90000,0) ∧
    free {n with prohibitions := bans} = .ok (70000,90000,0) ∧
    free {n with prohibitions := [.statute "запрет для взноса в компенсационный фонд" yes]} = .ok (70000,90000,0) ∧
    free {n with prohibitions := [.contract "спорное условие" .pending]} = .error (.factNeeded n.id) ∧
    free {n with deliveryProved := .decided true (t 22)} = .error (.factNeeded n.id) ∧
    atDay {n with deliveryProved := .decided true (t 22)} 18 22 = .ok (0,20000,70000) := by
  repeat' first | apply And.intro | rfl

private def splitAdvance := {advance with schedule := [⟨21,40000⟩,⟨12,30000⟩],accountsForPrincipal := by decide}
private def staged := {n with active := Claim.ofInstallments counter "рубль" splitAdvance,delivery := .received 15}
private def inStages (day seen : Nat) (cap : Option Nat := none) := position [{staged with limit := cap}]
  (t day 24) (t seen 24) {book with duties := [duty contract price 11,duty counter splitAdvance 13]}
private def timeOf (x : Notice String) := do
  let r ← evaluate book [x] (t 30)
  return r.entries.map (fun (row : Setoff.Match) => (row.effective,row.units))
example :
    inStages 11 15 = .ok (70000,120000,30000) ∧ inStages 12 15 = .ok (40000,90000,30000) ∧
    inStages 16 16 = .ok (40000,60000,30000) ∧ inStages 21 21 = .ok (0,20000,70000) ∧
    inStages 21 21 (some 35000) = .ok (35000,55000,35000) ∧
    timeOf {n with activeEarlyByLaw := some ("специальная норма",t 5)} = .ok [(t 10,70000)] ∧
    timeOf {n with active := {n.active with term := .onDemand none}} = .ok [(t 10,70000)] ∧
    timeOf {n with active := {n.active with term := .noDeadline none},passiveEarly := some ("договор",t 5)} =
      .ok [(t 5,70000)] ∧
    timeOf {n with passive := {n.passive with term := .onDemand none}} = .ok [] ∧
    timeOf {n with compatibleFrom := some (t 16)} = .ok [(t 16,70000)] ∧
    timeOf {n with compatibleFrom := some (t 19)} = .ok [] := by
  repeat' first | apply And.intro | rfl

private def waived : Record String String := ⟨n.passive.target,"частичное прекращение",t 8,.part ⟨40000,60000⟩,
  yes,.event (.contract "соглашение") yes⟩
-- Перестановка равных по времени проводок сохраняет их кратность и адреса.
private def postingSample (entries : List Setoff.Match) (rows : List (Record String String)) : Result String :=
  ⟨t 20,{book with records := rows},entries⟩

example :
    let a : Setoff.Match := ⟨n.id,t 14,t 18,0,0,1,(contract,price.id)⟩
    let b := {a with passiveStart := 1}
    let other := {waived with target := n.active.target}
    let original := postingSample [a,a,b] [waived,other]
    original.agreesOnPostings (postingSample [b,a,a] [other,waived]) = true ∧
    original.agreesOnPostings (postingSample [a,b,b] [waived,other]) = false ∧
    original.agreesOnPostings (postingSample [a,a,b] [waived,waived]) = false := by
  exact ⟨rfl,rfl,rfl⟩

private def holes := do
  let r ← evaluate {book with records := [waived]} [n] (t 20)
  let again ← evaluate r.book [n,n] (t 20)
  return (r.entries.map (fun (x : Setoff.Match) => (x.activeStart,x.passiveStart,x.units)),
    again.entries == r.entries,again.book.records == r.book.records,← again.remaining n.passive.target (t 18))
example : holes = .ok ([(0,30000,10000),(10000,60000,60000)],true,true,0) := by rfl

private def secondDebt : Security.Installments String String :=
  ⟨"возврат переплаты",advance.debtor,advance.creditor,1,30000,[⟨12,30000⟩],by decide,[]⟩
private def twoActive : Book String String := {book with duties := duty "аренда" secondDebt 13 :: book.duties}
private def second := {n with
  id := "второе заявление",active := Claim.ofInstallments "аренда" "рубль" secondDebt,delivery := .received 19}
private def both (rows : List (Notice String)) := do
  let r ← evaluate twoActive rows (t 25)
  return (r.applied n.id,r.applied second.id,← r.remaining n.passive.target (t 20),← r.remaining second.active.target (t 20))
private def large := {advance with principal := 110000,schedule := [⟨14,110000⟩],accountsForPrincipal := by decide}
private def concurrent (order : Nat) := position [{n with
    active := Claim.ofInstallments counter "рубль" large,delivery := .received 16,orderInDay := order}]
  (t 18) (t 20) {book with duties := [duty contract price 11,duty counter large 15]}
set_option maxHeartbeats 500000 in
example :
    both [n,second] = .ok (70000,20000,0,10000) ∧ both [second,n] = both [n,second] ∧
    both [n,{second with delivery := n.delivery}] = .error .chronology ∧
    both [n,{second with delivery := n.delivery,prohibitions := bans}] = .ok (70000,0,20000,30000) ∧
    both [n,{n with limit := some 1}] = .error (.conflictingEntry n.id) ∧
    concurrent 23 = .ok (0,0,110000) ∧ concurrent 24 = .error .chronology ∧ concurrent 25 = .ok (20000,0,90000) := by
  repeat' first | apply And.intro | rfl

-- Три компонента ст. 319 и начисленные отдельно проценты по ст. 395.
private def opening : PaymentComponents.Debt := ⟨3000,7000,100000,2000⟩
private def combinedDebt : Security.Installments String String :=
  ⟨"денежное требование",price.debtor,price.creditor,1,opening.total,[⟨10,opening.total⟩],by decide,[]⟩
private def breakdown (priority := PaymentComponents.statutory) := do
  let target := Claim.ofInstallments contract "рубль" combinedDebt
  let input : Book String String := {duties := [duty contract combinedDebt 11,duty counter advance 15]}
  let r ← evaluate input [{n with passive := target,limit := some 60000}] (t 18)
  return ← r.components target.target opening (t 18) priority
private def principalFirst : PaymentComponents.Priority := ⟨.principal,.costs,.useInterest,by decide⟩
example :
    breakdown = .ok ⟨0,0,50000,2000⟩ ∧ breakdown principalFirst = .ok ⟨3000,7000,40000,2000⟩ ∧
    breakdown = .ok (opening.settle 60000).remaining ∧
    breakdown principalFirst = .ok (opening.settle 60000 principalFirst).remaining := by
  repeat' first | apply And.intro | rfl

private def anotherPrice : Security.Installments String String :=
  ⟨"цена второй поставки",price.debtor,price.creditor,1,30000,[⟨10,30000⟩],by decide,[]⟩
private def split (order : PaymentAllocation.Order) (amount : Nat) := do
  let other := Claim.ofInstallments "поставка" "рубль" anotherPrice
  let ledger := {book with duties := duty "поставка" anotherPrice 11 :: book.duties}
  let r ← allocateTwo ledger {n with limit := some amount} other order (t 18)
  let bal := fun k => (r.remaining k (t 18)).mapError AllocationIssue.history
  return (← bal n.active.target,← bal n.passive.target,← bal other.target)
private def equalPriority := PaymentAllocation.datedOrder 10 10 .unsecured .unsecured 18 .absent
example :
    split equalPriority 40000 = .ok (30000,60000,20000) ∧
    split (.firstThen .second) 40000 = .ok (30000,80000,0) ∧
    split (.only .second) 40000 = .ok (40000,90000,0) ∧
    split equalPriority 1 = .error (.shares .fractionalUnit) := by
  repeat' first | apply And.intro | rfl

-- Родовые вещи: самостоятельные обязательства передать зерно в килограммах.
private def wheat (id fromParty toParty : String) (kg day : Nat) : Security.Installments String String :=
  ⟨id,fromParty,toParty,1,kg,[⟨day,kg⟩],by simp,[]⟩
private def grain (grade : String) := do
  let a := wheat "поставка по А" "элеватор" "хозяйство" 100 12
  let p := wheat "возврат по Б" "хозяйство" "элеватор" 75 10
  let claim := fun (contract grade : String) (debt : Security.Installments String String) =>
    {Claim.ofInstallments contract "кг" debt with subject := .goods "пшеница" grade "кг"}
  let x : Notice String := {
    id := "зерно",active := claim "А" "3 класс" a,passive := claim "Б" grade p,
    declarant := a.creditor,recipient := a.debtor,delivery := .deemedDelivered 14}
  let b : Book String String := {duties := [duty "А" a 13,duty "Б" p 11]}
  let res ← evaluate b [x] (t 14)
  return (res.applied x.id,← res.remaining x.active.target (t 14),← res.remaining x.passive.target (t 14))
example : grain "3 класс" = .ok (75,25,0) ∧ grain "4 класс" = .ok (0,100,75) := by constructor <;> rfl

-- Для разнородных предметов стороны могут определить собственные
-- условия прекращения двух требований по ст. 407.
private def agreed := do
  let different := {n with passive := {n.passive with subject := .goods "зерно" "3 класс" "кг"}}
  let grainDebt := wheat "передача зерна" price.debtor price.creditor 100 10
  let grainTarget := (duty "зерно" grainDebt 11).target
  let passive := {different.passive with target := grainTarget,term := .dated [⟨t 10,100⟩]}
  let base : Book String String := {duties := [duty counter advance 15,duty "зерно" grainDebt 11]}
  let r ← evaluate base [{different with passive}] (t 20)
  let terms : Pact String String := {
    id := "соглашение",left := price.debtor,right := price.creditor,effective := t 19,
    leftAssented := yes,rightAssented := yes,lawful := yes,consistentWithNature := yes,
    legs := [⟨n.active.target,.part ⟨0,40000⟩,none⟩,⟨grainTarget,.part ⟨0,60⟩,none⟩]}
  let after := {r.book with pacts := [terms]}
  return (r.applied n.id,← after.remaining n.active.target (t 20) (t 20),← after.remaining grainTarget (t 20) (t 20))
example : agreed = .ok (0,30000,40) := by rfl

example : position [n] (t 18) (t 18) {book with duties := [
    duty contract price 11,duty counter {advance with payments := [⟨17,70000⟩]} 15]} = .ok (0,90000,0) := by rfl

private def afterProperty (extent : Extent) := do
  let agreement : Accord.Agreement String String := {
    id := "отступное по цене",debt := n.passive.target,substitute := "станок",different := by decide,
    signed := t 12,period := .agreed (t 15),debtorAssented := yes,creditorAssented := yes,
    lawful := yes,consistentWithNature := yes,coverage := .named [⟨n.passive.target,extent,none⟩]}
  let x : Accord.Transfer String String := {
    fromParty := price.debtor,toParty := price.creditor,item := agreement.substitute,offered := t 15,
    tendered := yes,conforms := yes,received := some (t 15,yes)}
  let base ← agreement.bookAt book (some x) (t 20) (t 20)
  let r ← evaluate base [n] (t 20)
  return (r.applied n.id,← r.remaining n.active.target (t 18),← r.remaining n.passive.target (t 18))

example :
    afterProperty (.part ⟨40000,60000⟩) = .ok (70000,0,0) ∧
    afterProperty .whole = .ok (0,70000,0) := by constructor <;> rfl

end Obligations.SetoffExamples
