import Obligations.IndemnityTransfer

namespace Obligations.IndemnityExamples
open Indemnity
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
private abbrev C := Case String String
private def t (d : Nat) : Moment := ⟨d,0⟩
private def yes := Evidence.decided true (t 1)
private def no := Evidence.decided false (t 1)
private def clause : Agreement String String := {
  contract := "продажа 100% доли",id := "расходы по старым искам",debtor := "продавец",creditor := "покупатель",
  agreed := t 2,kind := .participationInterest,bothInBusiness := no,individualParty := yes,
  explicitIndemnity := yes,clauseConcluded := yes,clauseValid := yes,risk := "иск по прежней операции",target := "общество",
  protectedLosses := [("судебные расходы","общество")],currency := "рубль",price := some (.measured 8000 (some 80000))}
private def ref (a : Agreement String String) : Damages.Ref String String :=
  ⟨a.contract,a.id,"первый случай",a.debtor,a.creditor,t 5⟩
private def event (a : Agreement String String) : Event String String :=
  ⟨ref a,a.risk,a.target,.decided true (t 5),yes,yes,no⟩
private def loss (r : Damages.Ref String String) (id kind who : String) (time : Timing) (n : Nat) : Loss String String :=
  ⟨r,id,kind,who,time,yes,yes,yes,.established n (t 9)⟩
private def lawyers := loss (ref clause) "защита" "судебные расходы" clause.target (.incurred (t 7)) 90000
private def experts := loss (ref clause) "экспертиза" "судебные расходы" clause.target (.future (t 25) (t 9)) 30000
private def payment (a : Agreement String String) (id : String) (d n : Nat)
    (split : Option (List (String × Nat)) := some []) : Cash String String :=
  ⟨ref a,id,a.currency,t d,t d,a.debtor,a.creditor,n,.indemnity split⟩
private def returned : Cash String String :=
  ⟨ref clause,"возврат пошлины",clause.currency,t 8,t 9,"казначейство",clause.target,10000,.restoration lawyers.id⟩
private def part := payment clause "первый платёж" 11 25000
private def corporate : C := {
  clause,event := event clause,market := {place := "Москва",currency := clause.currency},
  losses := [lawyers,experts],cash := [returned,part],completeThrough := t 40}
private def amount (c : C) (day := 16) (seen := 30) := c.balance (t day) (t seen)
private def withTerms (a : Agreement String String) := {corporate with clause := a}

example :
    amount corporate = .ok 55000 ∧ amount corporate 4 = .ok 0 ∧ amount corporate 7 = .ok 72000 ∧
    amount corporate 8 = .ok 64000 ∧ amount corporate 9 = .ok 80000 ∧
    amount {corporate with losses := [lawyers,{experts with established := no}]} = .ok 39000 ∧
    amount {corporate with losses := [lawyers,lawyers,experts],cash := [part,part,returned,returned]} = .ok 55000 ∧
    amount {corporate with baseInvalid := yes} = .ok 55000 ∧ amount {corporate with baseNotConcluded := yes} = .ok 55000 ∧
    amount (withTerms {clause with clauseValid := no}) = .ok 0 ∧
    amount (withTerms {clause with kind := .other}) = .ok 0 ∧
    amount (withTerms {clause with kind := .shares}) = .ok 55000 ∧
    amount (withTerms {clause with kind := .corporate}) = .ok 55000 ∧
    corporate.duty (t 16) (t 30) Prod.mk =
      .ok (some ⟨clause.debtor,clause.creditor,.perform ("рубль",55000)⟩) := by repeat' first | apply And.intro | rfl

private def dependent := withTerms {clause with survivesInvalidity := false}
private def eventCase (e : Event String String) := {corporate with event := e}
private def contrary := {corporate.event with independentOfBreach := no}
private def manufactured := {corporate.event with procuredInBadFaith := yes}
private def enlarged (proof : Evidence) (decision : Option Nat) (closed := some (t 19)) : C :=
  {corporate with review := some ⟨proof,closed,decision.map (fun n => ⟨ref clause,t 20,80000,n⟩)⟩}

example :
    amount {dependent with baseInvalid := yes} = .ok 0 ∧ amount {dependent with baseInvalid := no} = .ok 55000 ∧
    amount dependent = .error .agreement ∧ amount (withTerms {clause with explicitIndemnity := no}) = .ok 0 ∧
    amount (withTerms {clause with price := none}) = .ok 0 ∧ amount (eventCase contrary) = .ok 0 ∧
    amount (eventCase manufactured) = .ok 0 ∧ amount (eventCase {corporate.event with target := "другой ответчик"}) = .ok 0 ∧
    amount {corporate with losses := [{lawyers with harmsBeneficiary := no}, {experts with causedByEvent := no}]} = .ok 0 ∧
    amount (enlarged no none) = .ok 55000 ∧ amount (enlarged .pending none) = .ok 55000 ∧
    amount (enlarged .pending none none) = .error .intent ∧ amount (enlarged yes none) = .error .ruling ∧
    amount (enlarged yes (some 65000)) = .ok 40000 ∧ amount (enlarged yes (some 80000)) = .ok 55000 ∧
    amount (enlarged no (some 65000)) = .error .ruling ∧ amount (enlarged yes (some 81000)) = .error .ruling := by
  repeat' first | apply And.intro | rfl

-- Экспортное ограничение делает поставку невозможной. Стороны прямо приняли
-- этот риск и определили твёрдую сумму при положительной имущественной потере.
private def exportTerm : Agreement String String := {clause with
  contract := "экспорт станков",id := "экспортный запрет",kind := .other,bothInBusiness := yes,individualParty := no,
  risk := "запрет вывоза",target := clause.debtor,protectedLosses := [("расходы","покупатель")],price := some (.fixed 60000)}
private def expense := {lawyers with
  ref := ref exportTerm,kind := "расходы",bearer := exportTerm.creditor,value := .judicial none}
private def exportCase : C := {corporate with
  clause := exportTerm,event := event exportTerm,losses := [expense],cash := []}

example :
    amount exportCase = .ok 60000 ∧ amount {exportCase with losses := []} = .ok 0 ∧
    amount {exportCase with losses := [{expense with established := .pending}]} = .error (.loss expense.id) ∧
    amount {exportCase with losses := [{expense with established := no}]} = .ok 0 ∧
    amount {exportCase with losses := [{expense with id := "ещё",established := .pending},expense]} = .ok 60000 ∧
    amount {exportCase with clause := {exportTerm with price := some (.measured 10000 none)}} =
      .error (.valuation (.estimateRequired expense.id)) ∧
    amount {corporate with cash := [part,{part with amount := 20000}]} = .error (.conflict part.id) ∧
    amount {corporate with losses := [lawyers,{lawyers with value := .established 10000 (t 9)}]} =
      .error (.conflict lawyers.id) := by repeat' first | apply And.intro | rfl

-- Оборудование субподрядчика повреждено посторонним лицом на строительстве.
private def works : Agreement String String := {exportTerm with
  contract := "субподряд",id := "риск повреждения",debtor := "генподрядчик",creditor := "субподрядчик",
  risk := "повреждение оборудования",target := "субподрядчик",protectedLosses := [("имущество","субподрядчик")],
  price := some (.measured 10000 none)}
private def harm := loss (ref works) "ремонт" "имущество" works.creditor (.incurred (t 7)) 100000
private def tortRef : Damages.Ref String String := ⟨"причинение вреда","возмещение","повреждение","крановщик",works.creditor,t 5⟩
private def tort : ThirdPartyClaim String String := ⟨ref works,tortRef,"требование к крановщику",yes,yes⟩
private def tortLoss : Damages.File String String := {
  ref := tortRef,market := corporate.market,completeThrough := t 40,
  heads := [⟨"самостоятельный размер вреда",t 7,yes,.actual (.established 70000 (t 8))⟩]}
private def paidByWrongdoer (name : String) (d n : Nat) : Cash String String :=
  ⟨ref works,name,works.currency,t d,t d,tortRef.debtor,works.creditor,n,.restoration harm.id⟩
private def direct := paidByWrongdoer "прямая выплата" 9 10000
private def onRetained := paidByWrongdoer "по остатку" 14 5000
private def advance := payment works "платёж А" 12 35000 (some [(tort.right,35000)])
private def rest := payment works "платёж Б" 16 40000 (some [(tort.right,40000)])
private def equipment : C := {exportCase with
  clause := works,event := event works,losses := [harm],cash := [rest,direct,onRetained,advance]}

private abbrev Ledger := ClaimTransfer.File String String String
private def record (p : Cash String String) (retained : Nat) : ClaimTransfer.Entry String (ClaimTransfer.Posting String String String) :=
  ⟨tort.right,p.id,p.paid,.payAllocated ⟨p.payer,p.recipient,p.currency,p.amount,false⟩ retained⟩
private def original : Ledger := {
  claim := ⟨tort.right,tortRef.debtor,works.creditor,works.currency,70000,true,.ordinary⟩,opening := t 8,completeThrough := t 40,
  proposal := {id := "А",move := ⟨tort.right,tortRef.debtor,works.creditor,works.debtor,t 12⟩,route := .agreement false false},
  payments := [record direct 0,record onRetained 5000]}
private def continuation : Ledger := {original with
  opening := t 15,proposal := {original.proposal with id := "Б",move := {original.proposal.move with effective := t 16}},
  payments := []}
private def positions (c := equipment) (debt := tort) (day := 16) (other := [continuation]) :
    Except (Issue String) (List (Nat × Nat)) := do
  let branches ← c.transfers debt tortLoss (some ⟨tortRef,.liable⟩) original other (t day) (t 30)
  branches.mapM fun (branch : ClaimTransfer.Statutory.Case String String String) => do
    let a ← (branch.atTime branch.ledger.completeThrough (t 30)).mapError Issue.transfer
    return (if a.finding.passes then a.retained else a.remaining, if a.finding.passes then a.holderBalance else 0)

example :
    amount equipment = .ok 10000 ∧ positions equipment tort 11 = .ok [(60000,0)] ∧
    positions equipment tort 12 = .ok [(25000,35000)] ∧
    positions = .ok [(20000,35000),(0,20000)] ∧
    positions equipment tort 16 [] = .error .allocation ∧
    positions equipment {tort with wrongfulAct := no} = .ok [(55000,0),(55000,0)] ∧
    positions {equipment with cash := [direct,onRetained]} tort 12 = .ok [(60000,0)] := by
  repeat' first | apply And.intro | rfl

private def title (c := equipment) (day := 16) (opening := original) (later := [continuation]) := do
  let s ← c.title tort tortLoss (some ⟨tortRef,.liable⟩) opening later (t day) (t 30)
  return (s.victim,s.indemnifier,s.discharged)
private def collect (id : String) (day n : Nat) : ClaimTransfer.Entry String (ClaimTransfer.Posting String String String) :=
  ⟨tort.right,id,t day,.pay ⟨tortRef.debtor,works.debtor,works.currency,n,false⟩⟩
private def collectedA := {original with payments := original.payments ++ [collect "в счёт А" 17 3000]}
private def collectedB := {continuation with payments := [collect "в счёт Б" 18 4000]}
private def uncertain := {equipment with cash := [{advance with kind := .indemnity none}]}
private def small := {equipment with clause := {works with price := some (.fixed 30000)}}

example :
    title equipment 11 = .ok (60000,0,10000) ∧ title equipment 12 = .ok (25000,35000,10000) ∧
    title = .ok (0,55000,15000) ∧ title equipment 18 collectedA [collectedB] = .ok (0,48000,22000) ∧
    title small 12 = .ok (30000,30000,10000) ∧ amount small 12 = .ok 0 ∧
    amount uncertain 12 = .ok 65000 ∧ title uncertain 12 = .error .allocation ∧
    title equipment 18 collectedA [{continuation with payments := [collect "в счёт А" 17 3000]}] =
      .error (.conflict "в счёт А") ∧
    title equipment 16 {original with claim := {original.claim with quantity := 100000}} = .error .scope := by
  repeat' first | apply And.intro | rfl

private def exhausted := {equipment with cash := [direct,
  payment works "А" 12 60000 (some [(tort.right,60000)]),payment works "Б" 16 10000 none]}
private def onlyDirect := {original with payments := [record direct 0]}

example : title exhausted 16 onlyDirect [] = .ok (0,60000,10000) ∧
    title exhausted 16 onlyDirect [continuation] = .ok (0,60000,10000) ∧
    amount exhausted = .ok 20000 := by repeat' first | apply And.intro | rfl

end Obligations.IndemnityExamples
