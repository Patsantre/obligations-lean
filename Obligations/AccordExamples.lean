import Obligations.Accord
import Obligations.DelayMoney
import Obligations.PerformanceDocuments

namespace Obligations.AccordExamples
open Accord Discharge
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
private def t (d : Nat) (h := 0) : Moment := ⟨d,h⟩
private def yes := Evidence.decided true (t 1)
private def no := Evidence.decided false (t 1)

private def loan : Security.Installments String String :=
  ⟨"возврат займа","заёмщик","заимодавец",1,120000,[⟨10,120000⟩],by decide,[⟨9,30000⟩]⟩
private def principal : Duty String String :=
  ⟨{schedule := Delay.Schedule.ofInstallments "заём А" "просрочка возврата" loan 11 (t 40)},true⟩
private def aux : Duty String String := ⟨{schedule := {principal.case.schedule with
  ref := {principal.case.schedule.ref with duty := "начисленный штраф"},units := 6000,
  opens := t 11,due := [⟨t 11,6000⟩],paid := []}},true⟩
private def other : Duty String String := ⟨{schedule := {principal.case.schedule with
  ref := {principal.case.schedule.ref with contract := "заём Б"}}},true⟩
private def book : Book String String := {duties := [principal,aux,other]}
private def a : Agreement String String := {
  id := "отступное за заём А",debt := principal.target,accessories := [aux.target],substitute := "передача генератора № 7",
  different := by decide,signed := t 12,period := .agreed (t 16 24),debtorAssented := yes,creditorAssented := yes,
  lawful := yes,consistentWithNature := yes}
private def offer : Transfer String String := {
  fromParty := loan.debtor,toParty := loan.creditor,item := a.substitute,offered := t 13,tendered := yes,conforms := yes}
private def delivered := {offer with received := some (t 14 12,yes)}
private def atTime (agreement : Agreement String String) (x : Option (Transfer String String)) (when : Moment)
    (d := principal) (seen := t 30) := do
  let v ← agreement.original book x d.target when seen
  return (v.remaining,v.demandablePastDue.certain,v.demandablePastDue.possible)

example :
    atTime a none (t 11) = .ok (90000,90000,90000) ∧ atTime a none (t 12) = .ok (90000,0,0) ∧
    atTime a (some offer) (t 16 24) = .ok (90000,0,0) ∧ atTime a none (t 17) = .ok (90000,90000,90000) ∧
    atTime a (some delivered) (t 14 11) = .ok (90000,0,0) ∧ atTime a (some delivered) (t 14 12) = .ok (0,0,0) ∧
    atTime a (some delivered) (t 15) aux = .ok (0,0,0) ∧
    atTime a (some delivered) (t 15) other = .ok (90000,90000,90000) ∧
    atTime {a with allowsOriginalDemandDuringPeriod := true} none (t 14) = .ok (90000,90000,90000) ∧
    atTime {a with creditorAssented := no} (some delivered) (t 14 24) = .ok (90000,90000,90000) ∧
    atTime {a with lawful := no} (some delivered) (t 14 24) = .ok (90000,90000,90000) := by
  repeat' first | apply And.intro | rfl

-- Договором точно названы 40 тысяч из непогашенных 90 тысяч.
private def part := {a with coverage := .named [⟨principal.target,.part ⟨30000,70000⟩,none⟩]}
private def early := {a with signed := t 6,period := .agreed (t 6),coverage := .named [⟨principal.target,.whole,none⟩]}
private def immediate := {offer with offered := t 6,received := some (t 6,yes)}
private def overdue := {offer with offered := t 17}
private def paidBook : Book String String := {duties := [
  {principal with case := {principal.case with schedule := {principal.case.schedule with paid := [⟨t 8,120000⟩]}}},aux,other]}

example :
    atTime early (some immediate) (t 5) = .ok (120000,0,0) ∧ atTime early (some immediate) (t 6) = .ok (0,0,0) ∧
    atTime part none (t 14) = .ok (90000,50000,50000) ∧ atTime part (some delivered) (t 15) = .ok (50000,50000,50000) ∧
    atTime part (some delivered) (t 15) aux = .ok (6000,6000,6000) ∧
    a.mustAccept book offer (t 20) = .ok (some true) ∧ a.mustAccept book overdue (t 20) = .ok (some false) ∧
    part.mustAccept paidBook offer (t 20) = .ok (some false) ∧
    a.mustAccept book {offer with conforms := no} (t 20) = .ok (some false) ∧
    atTime a (some {overdue with received := some (t 18,yes)}) (t 18) = .ok (0,0,0) ∧
    atTime a (some {delivered with item := "другой генератор"}) (t 15) = .ok (90000,0,0) ∧
    atTime a (some {delivered with toParty := "другой получатель"}) (t 15) = .ok (90000,0,0) ∧
    atTime a (some {delivered with received := some (t 14,.decided true (t 20))}) (t 15) principal (t 18) =
      .error (.factNeeded a.id) ∧
    atTime a (some {delivered with received := some (t 14,.decided true (t 20))}) (t 15) principal (t 20) =
      .ok (0,0,0) := by repeat' first | apply And.intro | rfl

private def reasonable := {part with period := .reasonable (some (t 16 24,.decided true (t 22)))}
private def refused := {offer with refused := some (t 13,yes),preventedPerformance := yes}
private def delay (x : Transfer String String) (when : Moment) := do
  let c ← a.history book (some x) principal.target when (t 30)
  let p ← c.position c.whole when (t 30)
  return (p.outstanding,p.creditorDefault.exact,p.debtorDelay.exact)
private def rates : Damages.DefaultInterest.Rates String := {
  depositsFrom := 1,keyFrom := 2,ruble := "рубль",year := fun _ => .common,deposits := fun _ _ _ => none,
  keyRate := fun _ => some 3650}
private def account := Damages.DefaultInterest.ofInstallments "заём А" "просрочка возврата" "рубль" "ЦФО" loan 11
  (t 40) rates (fun _ => .liable)
private def accrued (x : Option (Transfer String String)) := do
  let c ← (a.history book x principal.target (t 18 24) (t 30)).mapError Damages.DefaultInterest.Issue.damages
  let b ← c.bindAccount account
  let z ← b.accrued (t 18 24) (t 30)
  return (z.amount,z.firstCharged,z.lastCharged)

example :
    atTime reasonable none (t 14) principal (t 18) = .ok (90000,50000,90000) ∧
    atTime reasonable none (t 14) principal (t 22) = .ok (90000,50000,50000) ∧
    reasonable.mustAccept book offer (t 18) = .ok none ∧
    delay refused (t 17) = .ok (90000,some 90000,some 0) ∧
    delay {refused with conforms := no} (t 17) = .ok (90000,some 0,some 90000) ∧
    accrued none = .ok (720,some 11,some 18) ∧ accrued (some refused) = .ok (180,some 11,some 12) := by
  repeat' first | apply And.intro | rfl

private def land := {a with substitute := "собственность на участок № 5",different := by decide,rule := .onRegisteredTitle}
private def handed := {delivered with item := land.substitute}
private def registered := {handed with titleRegistered := some (t 16 12,yes)}
private def bank := {a with substitute := "платёж в согласованной валюте",different := by decide}
private def wire : BankPayment.Wire String String := ⟨"банк плательщика","банк кредитора","Тула",some 14,some 15⟩
private def transfer (w : BankPayment.Wire String String) := bankTransfer w loan.debtor loan.creditor bank.substitute (t 13) 12 yes
example :
    atTime land (some registered) (t 16 11) = .ok (90000,0,0) ∧
    atTime land (some registered) (t 16 12) = .ok (0,0,0) ∧
    land.registrationClaim book registered (t 15,yes) (t 15) (t 30) = .ok (some true) ∧
    land.registrationClaim book registered (t 15,yes) (t 16 12) (t 30) = .ok (some false) ∧
    land.registrationClaim book handed (t 15,no) (t 15) (t 30) = .ok (some false) ∧
    atTime bank (some (transfer wire)) (t 14 12) = .ok (0,0,0) ∧
    atTime bank (some (transfer {wire with payerBank := wire.creditorBank})) (t 14 12) = .ok (90000,0,0) ∧
    atTime bank (some (transfer {wire with payerBank := wire.creditorBank})) (t 15 12) = .ok (0,0,0) ∧
    atTime bank (some (transfer {wire with creditedToCreditorBank := none})) (t 15) = .ok (90000,0,0) := by
  repeat' first | apply And.intro | rfl

-- Проценты за уже истекшие дни вычисляются из исходного графика.
-- Отдельно выясняется, остался ли долг по ним после передачи генератора.
private def interestAndPrincipal (keepInterest : Bool) := do
  let c ← (a.history book none principal.target (t 13 24) (t 30)).mapError Damages.DefaultInterest.Issue.damages
  let ledger ← c.bindAccount account
  let gross := (← ledger.accrued (t 13 24) (t 30)).amount
  let interestDuty := {aux with case := {schedule := {aux.case.schedule with
    ref := {aux.case.schedule.ref with duty := "проценты за дни 11–13"},units := gross,opens := t 11,
    due := [⟨t 13 24,gross⟩]}}}
  let input := {book with duties := interestDuty :: book.duties}
  let terms := {a with
    accessories := interestDuty.target :: a.accessories,
    coverage := if keepInterest then .named [⟨principal.target,.whole,none⟩] else .wholeFamily}
  let current ← (terms.bookAt input (some delivered) (t 15) (t 30)).mapError Damages.DefaultInterest.Issue.damages
  let remaining := fun d => (current.remaining d (t 15) (t 30)).mapError Damages.DefaultInterest.Issue.damages
  return (gross,← remaining principal.target,← remaining interestDuty.target,← remaining aux.target)

private def combined := do
  let snapshot ← part.bookAt book (some delivered) (t 18) (t 30)
  let next := {part with
    id := "второе отступное",signed := t 15,period := .agreed (t 18),substitute := "передача насоса",different := by decide,
    coverage := .named [⟨principal.target,.part ⟨70000,95000⟩,none⟩]}
  let second := {delivered with item := next.substitute,offered := t 17,received := some (t 18,yes)}
  let current ← next.bookAt snapshot (some second) (t 18) (t 30)
  let doc : Instrument String String := ⟨principal.target,"расписка о займе",loan.debtor,loan.creditor,t 1,.whole,yes⟩
  let proof ← current.assess principal.target [⟨doc,loan.debtor,t 18,yes⟩] [] (t 18) (t 30)
  let history ← current.history principal.target (t 18) (t 30)
  return (proof.upper.recordedBalance,proof.upper.presumedExtinguished,proof.upper.unexcluded,history.schedule.paid.length)

example :
    interestAndPrincipal false = .ok (270,0,0,0) ∧ interestAndPrincipal true = .ok (270,0,270,6000) ∧
    combined = .ok (25000,25000,0,1) ∧
    atTime {a with signed := t 6} (some delivered) (t 15) aux = .ok (0,0,0) ∧
    atTime a (some {delivered with offered := t 10}) (t 15) = .ok (90000,0,0) ∧
    atTime a (some {delivered with received := some (t 12,yes)}) (t 15) = .error .chronology ∧
    atTime {a with period := .agreed (t 11)} none (t 15) = .error .chronology ∧
    atTime {a with coverage := .named [⟨other.target,.whole,none⟩]} none (t 15) = .error .scope := by
  repeat' first | apply And.intro | rfl

example : (match classify a.choice .creditorElection with
    | .inr alt => ChoiceOfPerformance.Fixes alt .awaitingChoice (.choiceBy .creditor) (.fixed a.substitute)
    | .inl _ => False) := by
  simp only [classify]
  exact ChoiceOfPerformance.Fixes.inTime (Or.inr rfl)

end Obligations.AccordExamples
