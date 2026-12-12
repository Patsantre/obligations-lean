import Obligations.Death
import Obligations.Forgiveness

namespace Obligations.DeathExamples
open Discharge Death
open ClaimTransfer.Statutory (Evidence)
private def t (day : Nat) (order := 0) : Surety.Moment := ⟨day,order⟩
private def yes (day := 1) := Evidence.decided true (t day)
private def no := Evidence.decided false (t 1)
private def loan : Key String := ⟨"заём","возврат","заёмщик","заимодавец"⟩
private def duty (k : Key String) (amount : Nat) (paid : List Delay.Entry := []) : Duty String String :=
  let ref := Damages.Ref.mk k.contract k.duty "просрок" k.debtor k.creditor (t 9)
  ⟨{schedule := ⟨ref,t 1,amount,[⟨t 9,amount⟩],paid,t 180⟩},true⟩
private def base : Book String String := {duties := [duty loan 120000 [⟨t 6,20000⟩]]}
private def death (who : String) : Event String := ⟨"открытие наследства",who,t 12,yes 14⟩
private def standard (k : Key String) (side : Side) : Bond String := ⟨k,side,no,no⟩
private def book : Key String := ⟨"авторский заказ","написать роман","автор","издательство"⟩
private def author : Bond String := ⟨book,.debtor,yes,no⟩
private def novel (day : Nat) (bond := author) := do
  let b ← (death "автор").personalBook bond {duties := [duty book 1]} (t day) (t 20)
  b.remaining book (t day) (t 20)
example : novel 11 = .ok 1 ∧ novel 12 = .ok 0 ∧
    (death "автор").status author (t 12) (t 12) = .error (.factNeeded "открытие наследства") ∧
    (death "издательство").status author (t 14) (t 20) = .ok .original := by
  repeat' first | apply And.intro | rfl

private def waiver : Forgiveness.Release String := {
  id := "прощено 10 тысяч",main := loan,formation := .signed (t 10) (yes 10),creditorAssented := yes,
  otherwiseValid := yes,thirdPartyRightsIntact := yes,donativeIntent := no,giftPermitted := no,
  coverage := .named [⟨loan,.part ⟨20000,30000⟩,none⟩]}
private def estate : Estate String String := {
  identified := yes 15,heirs := [⟨"Анна",yes 15,some 70000⟩,⟨"Борис",yes 20,some 40000⟩],
  journal := [⟨loan.duty,"Анна заплатила",t 21,.external ⟨"Анна",loan.creditor,"RUB",15000,.principal⟩⟩],
  otherEstatePayments := [⟨"открытие наследства","другой долг",t 19,("Анна",10000)⟩]}
private def inheritedLoan := do
  let before ← (waiver.apply base (t 12) (t 30)).mapError Issue.history
  let r ← (death loan.debtor).debtorBalance (standard loan .debtor) before.book estate "RUB"
    (t 22) (t 30) (fun _ n => n)
  return (r.afterPayments,r.recoverable,r.claims.map (fun (o : Obligation String Nat) => (o.debtor,o.content)))
example : inheritedLoan = .ok (75000,some 75000,[("Анна",.perform 45000),("Борис",.perform 40000)]) := rfl

private def titles : List (ClaimTransfer.Statutory.Entitlement String String) :=
  [⟨"часть 1","Анна",.amount 40000,yes 16⟩,⟨"часть 2","Борис",.amount 60000,yes 16⟩]
private def receipts : List (ClaimTransfer.Statutory.AllocatedPayment String String String) :=
  [⟨"часть 1",⟨loan.duty,"уплачено Анне",t 18,.pay ⟨loan.debtor,"Анна","RUB",10000,false⟩⟩⟩]
private def claims (partition := true) := (death loan.creditor).creditorClaims (standard loan .creditor) base "RUB"
  titles partition receipts (t 22) (t 30) (fun _ n => n)
example : claims true = .ok [⟨loan.debtor,"Анна",.perform 30000⟩,⟨loan.debtor,"Борис",.perform 60000⟩] ∧
    claims false = .error (.rights .identifySuccessors) := ⟨rfl,rfl⟩

private def periodic : MaintenancePayments.Award String := {
  payer := "причинитель вреда",recipient := "потерпевший",purpose := .injuryToLifeOrHealth,initialAmount := 12000,
  first := {dueDay := 5,method := .specialStatute ⟨1,1,by decide,by decide⟩},
  second := {dueDay := 35,method := .specialStatute ⟨1,1,by decide,by decide⟩},successive := by decide}
private def wires : List (MaintenancePayments.Transfer String String) :=
  [⟨⟨"банк А","банк Б","Москва",some 7,some 8⟩,4000,.absent⟩]
private def widow : Applicant String := ⟨"супруга",yes,no,t 25,yes 25⟩
private def futureHealth : Key String := ⟨"возмещение вреда","будущие выплаты",periodic.payer,periodic.recipient⟩
example : (do
    let b ← (death periodic.recipient).personalBook ⟨futureHealth,.creditor,yes,no⟩
      {duties := [duty futureHealth 12000]} (t 40) (t 150)
    b.remaining futureHealth (t 40) (t 150)) = .ok 0 := rfl
private def arrears (apps : List (Applicant String)) (cut := 140)
    (rule := ClaimTransfer.IdentityRule.unresolved) :=
  (death periodic.recipient).healthArrears periodic wires (t 134 24) (t cut) (t 150) apps rule
example : arrears [widow] = .ok (.claim "супруга" 8000) ∧
    arrears [{widow with person := "иждивенец",cohabitingFamily := no,dependentUnableToWork := yes}] =
      .ok (.claim "иждивенец" 8000) ∧
    arrears [] 40 = .ok (.awaitingApplicants 8000) ∧ arrears [] = .ok (.estate 8000) ∧
    arrears [{widow with presented := t 135}] = .ok (.estate 8000) ∧
    arrears [widow,{widow with person := "сын"}] = .error .recipients := by
  repeat' first | apply And.intro | rfl

private def payerApplies := [{widow with person := periodic.payer}]
example : arrears payerApplies = .ok (.identityUnresolved 8000) ∧
    arrears payerApplies 140 .ordinary = .ok (.extinguishedByIdentity 8000) ∧
    arrears [widow] 140 .ordinary = .ok (.claim "супруга" 8000) := by
  repeat' first | apply And.intro | rfl

end Obligations.DeathExamples
