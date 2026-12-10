import Obligations.StatutoryDebtAccount
import Obligations.DebtAssumptionExamples

namespace Obligations.StatutoryDebtExamples
open StatutoryDebt
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
private abbrev C := Case String String String
private def t (day : Nat) (withinDay := 18) : Moment := ⟨day,withinDay⟩
private def yes (day : Nat) := Evidence.decided true (t day)
private def no (day : Nat) := Evidence.decided false (t day)
private def car := (DebtAssumptionExamples.automobileAssumption .ordinary).debt
private def r : Ref String String := ⟨car.contract,car.claim.id,"банкротство комиссионера",car.claim.debtor,car.claim.creditor,t 14⟩
private def principal := "комитент"
private def order : Commission String String := ⟨r.contract,r.predecessor,principal,yes 4,yes 4⟩
private def bankrupt : C := {ref := r,debt := car,ground := .commission (yes 15) order,establishedThrough := t 25}
private def payment (c : C) (id payer : String) (day amount : Nat) :
    ClaimTransfer.Entry String (DebtAssumption.Posting String String String) :=
  ⟨c.ref.debt,id,t day,.external ⟨payer,c.ref.creditor,c.debt.claim.item,amount,.principal⟩⟩
private def position (c : C) (day : Nat) (asOf := 25) :=
  (c.balance (t day) (t asOf) (fun _ n => n)).map (fun p =>
    (p.stage,p.afterPayments,p.recoverable,p.claims.map (fun o => (o.debtor,o.creditor,o.content))))
private def amount (c : C) (who : String) (n : Nat) := (who,c.ref.creditor,Content.perform n)
private def owners (c : C) (day : Nat) (asOf := 25) :=
  (c.atTime (t day) (t asOf)).map (fun o => (o.stage,o.holders.map Holder.person,o.effective))
private def assent (c : C) (people : List String) (day : Nat) (approve : Bool) : Assent String String :=
  ⟨c.ref,c.ref.creditor,people,t day,t day,approve⟩
private def successorPays := {bankrupt with journal := [payment bankrupt "комитент перечислил" principal 21 1500]}
example :
    owners bankrupt 13 = .ok (.original,[r.predecessor],none) ∧ owners bankrupt 14 14 = .error .evidence ∧
    owners bankrupt 14 = .ok (.passed,[principal],some (t 14)) ∧
    position successorPays 21 = .ok (.passed,2500,some 2500,[amount bankrupt principal 2500]) ∧
    position {successorPays with assents := [assent bankrupt [principal] 15 false]} 21 = position successorPays 21 ∧
    owners {bankrupt with ground := .commission (no 15) order} 18 = .ok (.original,[r.predecessor],none) ∧
    owners {bankrupt with ground := .commission (yes 15) {order with forPrincipal := no 4,followsInstructions := .pending}} 20 =
      .ok (.original,[r.predecessor],none) ∧
    owners {bankrupt with ground := .commission (yes 15) {order with transaction := "посторонняя продажа"}} 20 =
      .ok (.original,[r.predecessor],none) := by repeat' first | apply And.intro | rfl

private def reorganized (ground : Ground String String) : C := {bankrupt with ground}
private def special (back : Bool) : C := {
  bankrupt with ground := .otherLaw "специальная норма в условии примера" (yes 15) principal
                consent := .required (.nature "установленное личное значение") true back
                assents := [assent bankrupt [principal] 17 true]}
example :
    owners (reorganized (.reorganization .merger (yes 15) (.single principal))) 16 = .ok (.passed,[principal],some (t 14)) ∧
    owners (reorganized (.reorganization .conversion (yes 15) .unresolved)) 16 = .ok (.sameEntity,[r.predecessor],none) ∧
    owners (reorganized (.reorganization .division (yes 15) .unresolved)) 16 = .error .identifySuccessor ∧
    position (reorganized (.reorganization .division (yes 15) (.jointByLaw ["А","Б"]))) 20 =
      .ok (.passed,4000,some 4000,[amount bankrupt "А" 4000,amount bankrupt "Б" 4000]) ∧
    owners (special false) 16 = .ok (.awaitingConsent,[r.predecessor],none) ∧
    owners (special false) 17 = .ok (.passed,[principal],some (t 17)) ∧
    owners (special true) 16 16 = .ok (.awaitingConsent,[r.predecessor],none) ∧
    owners (special true) 16 18 = .ok (.passed,[principal],some (t 14)) ∧
    owners {(special false) with assents := [assent bankrupt ["другое лицо"] 17 true]} 20 =
      .ok (.awaitingConsent,[r.predecessor],none) := by repeat' first | apply And.intro | rfl

private def sale : Sale String String := ⟨"продавец","Иван","автомобиль",10000⟩
private def price := ClaimTransfer.Future.Right.salePrice sale "продажа Ивану" "цена машины" "RUB" (t 2)
  {maturity := .fixed ⟨20,20,by decide⟩}
private def er : Ref String String := ⟨price.contract,price.claim.id,"наследство Ивана",sale.buyer,sale.seller,t 10⟩
private def heirs : List (HeirFact String) := [⟨"Анна",yes 15,some 5000⟩,⟨"Борис",yes 17,some 4000⟩]
private def estateBase : C := {
  ref := er,debt := {DebtAssumption.Opening.ofRight price with through := t 25},
  ground := .inheritance (yes 11) (yes 11) (yes 17) heirs,establishedThrough := t 25}
private def estate : C := {estateBase with
  journal := [payment estateBase "при жизни" "Иван" 8 2000,payment estateBase "уплатила Анна" "Анна" 18 2000,
              payment estateBase "уплатил Борис" "Борис" 21 1000],
  otherEstatePayments := [⟨er.event,"другой долг Ивана",t 12,("Анна",1200)⟩]}
private def afterDeath (c : C) := {c with journal := c.journal.take 1}
example :
    owners estate 10 10 = .error .evidence ∧ owners estate 10 17 = .ok (.passed,["Анна","Борис"],some (t 10)) ∧
    position estate 9 = .ok (.original,8000,some 8000,[]) ∧
    position estate 20 = .ok (.passed,6000,some 5800,[amount estate "Анна" 1800,amount estate "Борис" 4000]) ∧
    position estate 21 = .ok (.passed,5000,some 4800,[amount estate "Анна" 1800,amount estate "Борис" 3000]) ∧
    position {estate with journal := estate.journal ++ estate.journal,
                          otherEstatePayments := estate.otherEstatePayments ++ estate.otherEstatePayments} 21 = position estate 21 ∧
    position (afterDeath {estate with ground := .inheritance (yes 11) (yes 11) (no 11) []}) 20 =
      .ok (.estate,8000,none,[]) ∧
    position {estate with otherEstatePayments := [⟨er.event,"уплатила Анна",t 18,("Анна",2000)⟩]} 21 = .error .scope := by
  repeat' first | apply And.intro | rfl

private def concert (g : Ground String String) : C := {
  ref := ⟨"выступление","личное исполнение","событие","исполнитель","организатор",t 10⟩
  debt := {
    contract := "выступление",claim := ⟨"личное исполнение","исполнитель","организатор","концерт",1,false,.ordinary⟩,
    exercise := {maturity := .fixed ⟨8,8,by decide⟩},time := t 2,through := t 25}
  ground := g,establishedThrough := t 25}
private def performance : Action String String String :=
  ⟨"выступление","личное исполнение",⟨"исполнитель","организатор",.perform "дать согласованный концерт"⟩,none⟩
private def personal := concert (.inheritance (yes 11) (no 11) .pending [])
private def latePlea := {estate with
  debt := {estate.debt with exercise := {estate.debt.exercise with firstDayTimeBarred := some 20}},
  pleas := [⟨er.debt,er.creditor,"Анна",t 21⟩]}
example :
    personal.action performance (t 9) (t 25) = .ok [performance.duty] ∧
    personal.action performance (t 12) (t 25) = .ok [] ∧
    position personal 12 = .ok (.personalDutyEnded,1,some 0,[]) ∧
    position latePlea 21 = .ok (.passed,5000,some 4800,[amount estate "Борис" 3000]) ∧
    owners {estate with ground := .inheritance (yes 11) (yes 11) (yes 11) [⟨"Анна",yes 15,none⟩]} 20 =
      .ok (.passed,["Анна"],some (t 10)) ∧
    position {estate with ground := .inheritance (yes 11) (yes 11) (yes 11) [⟨"Анна",yes 15,none⟩]} 20 =
      .error .valuation := by repeat' first | apply And.intro | rfl

private def imported : ClaimTransfer.Entry String (DebtAssumption.Posting String String String) :=
  ⟨er.debt,"уплатила Анна",t 18,.external ⟨"Анна",er.creditor,price.claim.item,2000,.carried⟩⟩
private def importedEstate := {estate with
  debt := {estate.debt with carried := [imported]},
  journal := estate.journal.filter (fun x => x.id != imported.id)}
private def corporate := reorganized (.reorganization .division (yes 15) (.jointByLaw ["А","Б"]))
example :
    position importedEstate 20 = .error .capacity ∧
    position {importedEstate with estateCharge := fun id => if id == imported.id then some (some "Анна") else none} 20 =
      position estate 20 ∧
    position {importedEstate with estateCharge := fun _ => some none} 20 =
      .ok (.passed,6000,some 6000,[amount estate "Анна" 3800,amount estate "Борис" 4000]) ∧
    position {corporate with journal := [payment corporate "юрлицо" "Б" 21 1500]} 21 =
      .ok (.passed,2500,some 2500,[amount corporate "А" 2500,amount corporate "Б" 2500]) ∧
    position {estate with journal := estate.journal ++ [payment estate "уплатила Анна" "Анна" 18 2300]} 21 =
      .error (.ledger .conflict) ∧
    position {estate with journal := [payment estate "при жизни" "Иван" 8 2000,payment estate "из наследства" "Анна" 18 8000]} 21 =
      .error .capacity := by repeat' first | apply And.intro | rfl

end Obligations.StatutoryDebtExamples
