import Obligations.Confusion

namespace Obligations.ConfusionExamples
open Confusion ClaimTransfer
open Surety (Moment)
private def t (day : Nat) (order := 0) : Moment := ⟨day,order⟩
private def yes (day : Nat) := Statutory.Evidence.decided true (t day)
private def old := "подрядчик"
private def debtor := "заказчик"
private def fund := "фонд"
private def rub := Setoff.Subject.money "рубль"
private def move (right fromP toP id : String) (day : Nat) : Proposal String String :=
  {id,move := ⟨right,debtor,fromP,toP,t day⟩,route := .agreement true true}
private abbrev Wire := Entry String (Posting String String Setoff.Subject)
private def cash (right id payer payee : String) (day units : Nat) : Wire :=
  ⟨right,id,t day,.pay ⟨payer,payee,rub,units,false⟩⟩
private def part (who : String) : Principal String := {
  contract := "подряд",dueDay := 4,chain := {base := {
    claim := ⟨"цена",debtor,old,rub,120000,true,.ordinary⟩,opening := t 1,completeThrough := t 40,
    proposal := move "цена" old who "уступка" 10,scope := {principal := .amount 75000},
    payments := [cash "цена" "платёж" debtor old 8 20000]}}}
private def another (c : Principal String) (q : Proposal String String) :=
  {c with chain := {c.chain with subsequent := [⟨q,none⟩]}}
private def returned := another (part fund) (move "цена" fund debtor "обратная уступка" 12)
private def result (c : Principal String) (day : Nat) := do
  let a := (← c.chain.atTime (t day)).account
  let (_,d) ← c.snapshot (t day)
  let b : Discharge.Book String String := {duties := [d]}
  let bal ← (b.remaining c.price.target (t day) (t day)).mapError (fun _ => ClaimTransfer.Issue.conflict)
  if bal != a.remaining then throw ClaimTransfer.Issue.conflict
  return (a.remaining,a.byPerformance,a.byIdentity,a.retained,a.receivedBy a.holder)
private def plusCash (c : Principal String) (row : Wire) :=
  {c with chain := {c.chain with base := {c.chain.base with payments := row :: c.chain.base.payments}}}
private def later := plusCash returned (cash "цена" "платёж в фонд" debtor fund 11 15000)
private def rule (c : Principal String) (how : IdentityRule) :=
  {c with chain := {c.chain with base := {c.chain.base with terms := {onIdentity := how}}}}
private def resale := move "цена" debtor "банк" "перепродажа" 13
example :
    result (part debtor) 9 = .ok (100000,20000,0,0,0) ∧
    result (part debtor) 10 = .ok (25000,20000,75000,25000,0) ∧
    result (plusCash (part debtor) (cash "цена" "остаток" debtor old 12 5000)) 12 =
      .ok (20000,25000,75000,20000,0) ∧
    result (another (part debtor) resale) 15 = .ok (25000,20000,75000,25000,0) ∧
    result later 12 = .ok (25000,35000,60000,25000,0) ∧
    result (rule (part debtor) .unresolved) 10 = .error .merger ∧
    result (rule (part fund) .unresolved) 10 = .ok (100000,20000,0,25000,0) := by
  repeat' first | apply And.intro | rfl

private def preserved := rule (part debtor) (.byStatute "специальная норма по условию")
private def demandAfter (c : Principal String) (day : Nat) :=
  (c.chain.claimsAt (t day) (fun _ n => n)).map Prod.snd
example :
    demandAfter preserved 10 = .ok none ∧
    result (another preserved resale) 15 = .ok (100000,20000,0,25000,0) ∧
    demandAfter (another preserved resale) 15 = .ok (some ⟨debtor,"банк",.perform 75000⟩) ∧
    demandAfter (another (part debtor) resale) 15 = .ok none := by
  repeat' first | apply And.intro | rfl

private def heirs : Statutory.Succession String String Setoff.Subject := {
  ledger := (part debtor).chain.base,event := .inheritance,openingEstablished := yes 16,allocatedAtOpening := true,
  successors := [⟨"Н1",debtor,.amount 40000,yes 16⟩,⟨"Н2","наследница",.amount 60000,yes 16⟩]}
private def inherited (e : Statutory.Succession String String Setoff.Subject) (seen : Nat) :=
  e.claimsAt (t 10) (t seen) [] (fun _ n => n)
example :
    inherited heirs 15 = .error .successionEvidence ∧
    inherited heirs 16 = .ok [⟨debtor,"наследница",.perform 60000⟩] ∧
    inherited {heirs with allocatedAtOpening := false} 16 = .error .identifySuccessors := by
  repeat' first | apply And.intro | rfl

private def united := "правопреемник"
private def u : Confusion.Union String := ⟨"запись",.merger,[old,debtor],united,⟨t 12,yes 15⟩⟩
private def registration (event : Confusion.Union String) (seen := 15) (c := part fund) := do
  let r ← event.atRegistration c (t seen)
  let bal ← (r.book.remaining c.price.target (t 12) (t seen)).mapError Confusion.Issue.history
  return (r.shares,r.extinguished,bal)
private def allShares := {u with predecessors := [old,debtor,fund]}
private def accession := {u with form := .accession,predecessors := [debtor],successor := old}
private def concurrent (order : List PriorEvent) := do
  let c := plusCash (part fund) (cash "цена" "перевод фонду" debtor fund 12 5000)
  return (← u.atRegistration c (t 15) .ordinary order).shares
example :
    registration u 14 = .error .evidence ∧
    concurrent [] = .error .chronology ∧
    concurrent [.payment "перевод фонду"] = .ok [⟨united,fund,70000⟩] ∧
    registration u = .ok ([⟨united,fund,75000⟩],25000,75000) ∧
    registration allShares = .ok ([],100000,0) ∧
    registration accession = .ok ([⟨old,fund,75000⟩],25000,75000) ∧
    registration {u with registration := ⟨t 12,.decided false (t 14)⟩} =
      .ok ([⟨debtor,fund,75000⟩,⟨debtor,old,25000⟩],0,100000) := by
  repeat' first | apply And.intro | rfl

private def bondId := "выпуск А, облигация 1"
private def surety := "поручитель"
private def issue : Principal String := {
  contract := "выпуск А",dueDay := 4,chain := {
    base := {
    claim := ⟨bondId,debtor,old,rub,100000,true,.ordinary⟩,opening := t 1,completeThrough := t 30,
    proposal := move bondId old surety "приобретение" 6,
    payments := [cash bondId "погашение части номинала" debtor surety 8 20000]},
    subsequent := [⟨move bondId surety fund "продажа" 11,none⟩]}}
private def bond : Bond String := {principal := issue,surety := {
  id := "поручительство",debtor,creditor := old,surety,scope := .specified bondId,
  formation := .writtenAgreement,effectiveFrom := 1,totalPaymentLimit := some 60000}}
private def bondClaims (b : Bond String) (day : Nat) :=
  (b.atTime (t day)).map fun r => (r.principalBalance,r.againstIssuer,r.againstSurety)
private def owe (who toP : String) (amount : Nat) : Option (Obligation String Nat) := some ⟨who,toP,.perform amount⟩
private def suretyPaid : Wire :=
  ⟨bondId,"выплата по поручительству",t 5,.paidForDebtor ⟨surety,old,rub,10000,false⟩⟩
private def afterPayment := {bond with principal := plusCash issue suretyPaid,suretyPaymentIds := [suretyPaid.id]}
example :
    bondClaims bond 5 = .ok (100000,owe debtor old 100000,owe surety old 60000) ∧
    bondClaims bond 6 = .ok (100000,owe debtor surety 100000,none) ∧
    bondClaims bond 8 = .ok (80000,owe debtor surety 80000,none) ∧
    bondClaims bond 11 = .ok (80000,owe debtor fund 80000,owe surety fund 60000) ∧
    bondClaims afterPayment 11 = .ok (70000,owe debtor fund 70000,owe surety fund 50000) ∧
    bondClaims {bond with surety := {bond.surety with activeOn := fun day => day < 10}} 11 =
      .ok (80000,owe debtor fund 80000,none) := by
  repeat' first | apply And.intro | rfl

private def lease : LeaseChange.Lease String := {
  initialRent := 1000,agreement := {
    reference := "аренда",actor := old,addressee := debtor,business := .both,
                                   grant := fun _ => {}}}
private def n : UnilateralExercise.Notice lease.agreement := {act := .terminate,delivery := .undelivered}
private def buy : TenantSale String := {
  leaseId := "аренда",premises := "склад",sale := ⟨old,debtor,"склад",5000000⟩,
  signed := ⟨t 10,yes 10⟩,registered := some ⟨t 13,yes 14⟩}
private def rent (s : TenantSale String) (day : Nat) :=
  s.rentForDay lease "склад" n day (day+5) (by omega) (t 25) (t 25)
example :
    rent buy 9 = .ok (owe debtor old 1000) ∧ rent buy 10 = .ok none ∧
    rent {buy with agreedStop := some (t 18)} 12 = .ok (owe debtor old 1000) ∧
    rent {buy with agreedStop := some (t 18)} 13 = .ok none ∧
    rent {buy with signed := ⟨t 10,.decided false (t 20)⟩} 16 = .ok (owe debtor old 1000) ∧
    rent {buy with registered := some ⟨t 13 12,yes 14⟩,agreedStop := some (t 18)} 13 = .error .periodAllocation := by
  repeat' first | apply And.intro | rfl

end Obligations.ConfusionExamples
