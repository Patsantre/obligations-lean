import Obligations.AssignedSetoff

namespace Obligations.AssignedSetoffExamples
open AssignedSetoff
open Surety (Moment)
private def t (day : Nat) (order := 0) : Moment := ⟨day,order⟩
private def old := "подрядчик"
private def customer := "заказчик"
private def fund := "фонд"
private def rub := Setoff.Subject.money "рубль"
private def p : ClaimTransfer.Proposal String String :=
  {id := "уступка",move := ⟨"цена",customer,old,fund,t 6⟩,route := .agreement true true}
private def letter : ClaimTransfer.Notice String String := {
  deal := p.id,right := p.move.right,sender := old,addressedTo := customer,namedCreditor := fund,
  identifiesScope := true,form := .signedPaper,sent := t 7,delivery := .received (t 10)}
private def price : Case String := {
  contract := "подряд",dueDay := 4,chain := {base := {
    claim := ⟨"цена",customer,old,rub,120000,true,.ordinary⟩,opening := t 1,completeThrough := t 40,
    proposal := p,scope := {principal := .amount 75000},notices := [letter]}}}

private def debt (amount opened dueDay : Nat) : Security.Installments String String :=
  ⟨"возврат аванса",old,customer,opened,amount,[⟨dueDay,amount⟩],by simp,[]⟩
private def mainDebt := debt 60000 3 12
private def active (d : Security.Installments String String) := Setoff.Claim.ofInstallments "аванс" "рубль" d
private def book (d : Security.Installments String String) : Discharge.Book String String :=
  {duties := [⟨{schedule := Delay.Schedule.ofInstallments "аванс" "просрочка" d 13 (t 40)},true⟩]}
private def basis : Basis String := ⟨"основание возврата",(active mainDebt).target,t 3,true⟩
private def n : Setoff.Notice String := {
  id := "заявление",declarant := customer,recipient := fund,delivery := .received 14,
  active := active mainDebt,passive := price.price}

-- Остатки у цедента и приобретателя, встречный долг цедента, погашенная сумма.
private def balances (c := price) (d := mainDebt) (source := basis) (statement := n)
    (reading := Reading.plenum54) := do
  let some r ← assess c (book d) source statement reading | return none
  let counter ← (r.ledger.remaining statement.active.target r.ledger.asOf).mapError Issue.history
  let full ← (r.ledger.remaining statement.passive.target r.ledger.asOf).mapError Issue.history
  if r.retained+r.holderRemaining != full then throw Issue.scope
  return some (r.retained,r.holderRemaining,counter,r.applied)

-- Одинаковые документы, срок встречного требования после уведомления.
example :
    (assess price (book mainDebt) basis n).map (Option.map AssignedSetoff.Result.applied) = .ok (some 0) ∧
    (assess price (book mainDebt) basis n .plenum54).map (Option.map AssignedSetoff.Result.applied) =
      .ok (some 60000) := by exact ⟨rfl,rfl⟩

private def shortDebt := debt 60000 3 8
private def payable := {n with active := active shortDebt}
private def longDebt := debt 90000 3 12
example :
    balances = .ok (some (45000,15000,0,60000)) ∧
    balances (reading := .sarbash2016) = .ok (some (45000,75000,60000,0)) ∧
    balances (d := shortDebt) (statement := payable) (reading := .sarbash2016) =
      .ok (some (45000,15000,0,60000)) ∧
    balances (statement := {n with delivery := .received 11}) = .ok (some (45000,75000,60000,0)) ∧
    balances (statement := {n with delivery := .undelivered}) = .ok none ∧
    balances (d := longDebt) (statement := {n with active := active longDebt}) = .ok (some (45000,0,15000,75000)) ∧
    balances (statement := {n with recipient := old}) = .ok (some (45000,75000,60000,0)) := by
  repeat' first | apply And.intro | rfl

private def laterDebt := debt 60000 11 12
private def lateNotice := {n with active := active laterDebt}
private def laterBasis := {basis with arisen := t 11}
private def disputed := {price with chain := {price.chain with base := {price.chain.base with
  notices := [{letter with delivery := .unproved}]}}}
private def demand := {lateNotice with active := {lateNotice.active with term := .onDemand none}}
example :
    balances (d := laterDebt) (source := laterBasis) (statement := lateNotice) = .ok (some (45000,75000,60000,0)) ∧
    balances (d := laterDebt) (statement := lateNotice) = .ok (some (45000,15000,0,60000)) ∧
    balances (d := laterDebt) (source := {basis with arisen := t 10}) (statement := demand) =
      .ok (some (45000,15000,0,60000)) ∧
    balances (c := disputed) = .ok (some (45000,15000,0,60000)) ∧
    balances (c := disputed) (reading := .sarbash2016) = .error (.notice .delivery) ∧
    balances (statement := {n with prohibitions := [.contract "условие" (.decided true (t 1))]}) =
      .ok (some (45000,75000,60000,0)) ∧
    balances (statement := {n with limit := some 10000}) = .ok (some (45000,65000,50000,10000)) := by
  repeat' first | apply And.intro | rfl

private abbrev Post := ClaimTransfer.Posting String String Setoff.Subject
private def pay (toParty : String) (units forRetained : Nat) : Post :=
  .payAllocated ⟨customer,toParty,rub,units,false⟩ forRetained
private def wire (id : String) (day : Nat) (post : Post) :=
  ClaimTransfer.Entry.mk p.move.right id (t day) post
private def withCash (rows : List (ClaimTransfer.Entry String Post)) :=
  {price with chain := {price.chain with base := {price.chain.base with payments := rows}}}
private def mixed := withCash [wire "до уступки" 5 (pay old 10000 0),
  wire "цеденту на его долю" 11 (pay old 5000 5000),wire "фонду" 13 (pay fund 20000 0)]
private def protectedCash := withCash [wire "уступленная часть до извещения" 8 (pay old 20000 0),
  wire "перечисление фонду" 13 (.forward "уступленная часть до извещения" ⟨old,fund,rub,20000,false⟩)]
example :
    balances (c := mixed) = .ok (some (30000,0,5000,55000)) ∧
    balances (c := protectedCash) = .ok (some (45000,0,5000,55000)) ∧
    balances (c := withCash [wire "новому" 13 (pay fund 20000 0)]) = .ok (some (45000,0,5000,55000)) := by
  repeat' first | apply And.intro | rfl

private def bank := "банк"
private def resale : ClaimTransfer.Proposal String String := {
  id := "вторая уступка",move := ⟨"цена",customer,fund,bank,t 13⟩,route := .agreement true true}
private def resold := {price with chain := {price.chain with subsequent := [⟨resale,none⟩]}}
private def beforeTransfer := {n with delivery := .received 5}
example :
    balances (c := resold) = .ok (some (45000,75000,60000,0)) ∧
    balances (c := resold) (statement := {n with recipient := bank}) = .ok (some (45000,15000,0,60000)) ∧
    balances (statement := beforeTransfer) = .ok (some (0,120000,60000,0)) := by
  repeat' first | apply And.intro | rfl

-- Если оба долга уже созрели до уступки, момент их способности к зачёту
-- сохраняется. Ни получение письма, ни дата перехода сами по себе его не сдвигают.
private def mature := debt 60000 3 4
private def effective := do
  let some r ← assess price (book mature) basis {n with active := active mature} | return []
  return r.ledger.entries.map (fun (e : Setoff.Match) => (e.effective,e.decision,e.units))
example : effective = .ok [(t 4,t 14,60000)] := by rfl

private def instalments : Security.Installments String String :=
  {mainDebt with schedule := [⟨12,30000⟩,⟨8,30000⟩],accountsForPrincipal := by decide}
private def divided := {n with active := active instalments}
private def advanceNotice := {letter with sent := t 4,delivery := .received (t 5),reportsCompletedTransfer := false}
private def preliminary := {price with chain := {price.chain with base := {price.chain.base with notices := [advanceNotice]}}}
private def learned (when : Moment) := do
  let some r ← assess preliminary (book laterDebt) laterBasis lateNotice .plenum54
    [⟨p.move.right,p.id,customer,when⟩] | return 0
  return r.applied
example :
    balances (d := instalments) (statement := divided) (reading := .sarbash2016) =
      .ok (some (45000,45000,30000,30000)) ∧
    balances (d := instalments) (statement := divided) = .ok (some (45000,15000,0,60000)) ∧
    learned (t 8) = .ok 0 ∧ learned (t 13) = .ok 60000 := by
  repeat' first | apply And.intro | rfl

end Obligations.AssignedSetoffExamples
