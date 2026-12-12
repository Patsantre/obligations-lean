import Obligations.StatutoryPayments
import Obligations.UniversalSuccession
import Obligations.ClaimScopeExamples
import Obligations.TransferredDefences

namespace Obligations.StatutoryTransferExamples
open ClaimTransfer ClaimTransfer.Statutory
open Surety (Moment)
private abbrev Asset := SecurityPayment.Asset String
private abbrev Ledger := File String String Asset
private abbrev C := Case String String Asset
private def t (d h : Nat) : Moment := ⟨d,h⟩
private def lease := ClaimScopeExamples.splitLease
private def debtor := lease.claim.debtor
private def owner := lease.claim.creditor
private def insurer := "страховщик"
private def make (name who : String) (day := 8) : Ledger := {lease with proposal := {
  id := name,move := ⟨lease.claim.id,debtor,owner,who,t day 9⟩,route := .agreement false false}}
private def leaseFile := make "С1" insurer
private def policy : Policy String String := ⟨"полис",lease.claim.id,owner,insurer,debtor,true,true,false,false⟩
private def cash (f : Ledger) (id instrument : String) (gross : Nat) (n : Option Nat) : Credit String String Asset :=
  let p := f.proposal
  ⟨id,p.id,p.move.right,instrument,p.move.toParty,p.move.fromParty,f.claim.item,p.move.effective,gross,n⟩
private def evidence (f : Ledger) (rs : List (Credit String String Asset)) : Receipts String String Asset :=
  {entries := rs,completeThrough := some f.proposal.move.effective}
private def first := cash leaseFile "выплата" policy.id 6500 (some 6000)
private def packet := evidence leaseFile [first,first,{first with id := "другой полис",instrument := "иной полис"}]
private def insured (f := leaseFile) (pol := policy) (rs := packet) := fromPolicy f pol rs
private def pay (id who : String) (day hour n : Nat) (retained := 0) : Entry String (Posting String String Asset) :=
  Entry.mk lease.claim.id id (t day hour) (Posting.payAllocated ⟨debtor,who,lease.claim.item,n,false⟩ retained)
private def letter (f : Ledger) (day : Nat) : Notice String String :=
  let p := f.proposal
  {deal := p.id,right := p.move.right,sender := p.move.fromParty,addressedTo := p.move.debtor,namedCreditor := p.move.toParty
   identifiesScope := true,form := .signedPaper,sent := p.move.effective,delivery := .received (t day 9)}
private def operations := [pay "до выплаты" owner 7 12 1000,pay "по старому адресу" owner 9 12 2000,
  pay "страховщику" insurer 11 12 1000,⟨lease.claim.id,"перечисление",t 12 12,
    .forward "по старому адресу" ⟨owner,insurer,lease.claim.item,2000,false⟩⟩,pay "остаток потерпевшего" owner 13 12 3000 3000]
private def insuredLease := insured {leaseFile with payments := operations,notices := [letter leaseFile 10]}
private def snapshot (c : Except Problem C) (cut : Moment) (seen : Option Moment := none) := do
  let s ← (← c).atTime cut (seen.getD cut)
  return (s.finding,s.holder,(if s.finding.passes then s.retained else s.remaining),
    (if s.finding.passes then s.holderBalance else 0),s.discharged,s.toForward)
private def owned (c : Except Problem C) (day := 8) := (snapshot c (t day 18)).map fun (_,_,x,y,_,_) => (x,y)
private def sourceCase (b : Basis String) (f := leaseFile) : Except Problem C := .ok {ledger := f,basis := b}

example :
    snapshot insuredLease (t 7 18) = .ok (.beforeTransfer,owner,9000,0,1000,0) ∧
    snapshot insuredLease (t 8 9) = .ok (.passed,insurer,3000,6000,1000,0) ∧
    snapshot insuredLease (t 9 18) = .ok (.passed,insurer,3000,4000,3000,2000) ∧
    snapshot insuredLease (t 11 18) = .ok (.passed,insurer,3000,3000,4000,2000) ∧
    snapshot insuredLease (t 12 18) = .ok (.passed,insurer,3000,3000,4000,0) ∧
    snapshot insuredLease (t 13 18) = .ok (.passed,insurer,0,3000,7000,0) ∧
    owned (insured leaseFile {policy with excludesSubrogation := true}) = .ok (10000,0) ∧
    owned (insured leaseFile {policy with excludesSubrogation := true,intentionalHarm := true}) = .ok (4000,6000) ∧
    owned (insured leaseFile {policy with coversThisLoss := false}) = .ok (10000,0) ∧
    owned (insured leaseFile {policy with insurer := debtor}) = .error .wrongInstrument := by
  repeat' first | apply And.intro | rfl

example :
    owned (insured leaseFile policy {}) = .error .receiptEvidence ∧
    owned (insured leaseFile policy (evidence leaseFile [])) = .ok (10000,0) ∧
    owned (insured leaseFile policy (evidence leaseFile [{first with amountForRight := none}])) = .error .allocation ∧
    owned (insured leaseFile policy (evidence leaseFile [{first with amountForRight := some 6600}])) = .error .allocation ∧
    owned (insured leaseFile policy (evidence leaseFile [first,{first with gross := 7000}])) = .error .conflictingReceipts ∧
    owned (insured leaseFile policy (evidence leaseFile [{first with payer := debtor},{first with id := "2",credited := t 9 9}])) =
      .ok (10000,0) ∧
    owned (insured leaseFile policy {packet with establishedOn := some (t 12 9)}) = .error .receiptEvidence ∧
    (snapshot (insured leaseFile policy {packet with establishedOn := some (t 12 9)}) (t 8 18) (some (t 12 9))).map
      (fun (_,_,_,n,_,_) => n) = .ok 6000 := by repeat' first | apply And.intro | rfl

private def acquiring := make "Н" "наследник"
private def inherited := sourceCase (.inheritance (.decided true (t 14 9)) .whole) acquiring
private def accepted := Evidence.decided true (t 8 9)
example :
    owned inherited 7 = .ok (10000,0) ∧ owned inherited 8 = .error .successionEvidence ∧
    snapshot inherited (t 8 9) (some (t 14 9)) = .ok (.passed,"наследник",0,10000,0,0) ∧
    owned (sourceCase (.inheritance (.decided false (t 8 9)) .whole) acquiring) = .error .identifySuccessors ∧
    owned (sourceCase (.inheritance .pending .whole) {acquiring with claim := {acquiring.claim with character := .maintenance}}) =
      .error .successionRegime ∧
    owned (sourceCase (.inheritance .pending .whole) {acquiring with payments := [pay "всё" owner 7 12 10000]}) =
      .ok (0,0) ∧
    owned (sourceCase (.reorganization .merger accepted none)) = .ok (0,10000) ∧
    owned (sourceCase (.reorganization .accession accepted none)) = .ok (0,10000) ∧
    owned (sourceCase (.reorganization .spinoff accepted none)) = .error .allocation ∧
    owned (sourceCase (.reorganization .division accepted (some (.amount 3000)))) = .error .identifySuccessors ∧
    owned (sourceCase (.reorganization .spinoff accepted (some (.amount 3000)))) = .ok (7000,3000) ∧
    owned (sourceCase (.reorganization .conversion accepted none)) = .ok (10000,0) := by
  repeat' first | apply And.intro | rfl

example :
    let court := fun (power : JudicialBasis String) (ruling : Evidence) => sourceCase (.judicial power ruling .whole)
    owned (court (.pledgedRight true true) accepted) = .ok (0,10000) ∧
    owned (court (.pledgedRight true false) accepted) = .ok (10000,0) ∧
    owned (court (.pledgedRight false true) accepted) = .ok (10000,0) ∧
    owned (court .noAuthority accepted) = .ok (10000,0) ∧
    owned (court (.other "специальная норма") .pending) = .error .courtEvidence ∧
    owned (sourceCase (.otherLaw "специальная норма" accepted (.amount 800))) = .ok (9200,800) := by
  repeat' first | apply And.intro | rfl

private def surety := "поручитель"
private def sureFile := make "П-выплата" surety
private def loanBook : Surety.RecoveryFile String String := {
  terms := {id := "договор П",debtor,creditor := owner,surety,formation := .writtenAgreement,
            scope := .specified lease.claim.id,effectiveFrom := 1,totalPaymentLimit := some 5000}
  loan := ⟨lease.claim.id,debtor,owner,1,10000,[⟨5,10000⟩],by decide,[]⟩
  journal := [⟨lease.claim.id,8,.principal,4000,some "договор П"⟩,⟨lease.claim.id,8,.interest,300,some "договор П"⟩]}
private def pledge := make "З-выплата" "залогодатель"
private def security : Pledge String String := ⟨"договор З",lease.claim.id,debtor,owner,"залогодатель",true⟩
private def pledged (f := pledge) (s := security) := fromPledge f s (evidence f [cash f "выручка" s.instrument 5000 (some 4000)])
private def priority : Except Problem (Nat × Nat × Nat) := do
  let c ← fromSurety sureFile loanBook
  let d ← c.distributeProceeds (t 8 18) (t 8 18) 7000
  return (d.toCreditor,d.toSurety,d.surplus)
example :
    owned (fromSurety sureFile loanBook) = .ok (6000,4000) ∧ priority = .ok (6000,1000,0) ∧
    owned (fromSurety sureFile {loanBook with terms := {loanBook.terms with totalPaymentLimit := some 4200}}) = .error .allocation ∧
    owned (fromSurety {sureFile with payments := [pay "несверенные деньги" owner 7 12 1000]} loanBook) = .error .differentRight ∧
    owned (pledged) = .ok (6000,4000) ∧
    owned (pledged (make "З-выплата" debtor) {security with owner := debtor}) = .ok (6000,0) := by
  repeat' first | apply And.intro | rfl

private def sales : PaymentAllocation.Sales String String Nat :=
  ⟨owner,debtor,⟨"цена",7,120,8,.unsecured⟩,⟨"вторая",8,120,8,.unsecured⟩,by decide⟩
private def offer : RecipientPayment.Tender sales :=
  ⟨.first,"получатель",{basis := .simplePaperFromAgent,identityProvedOn := some 8}⟩
private def third (authority : ProperRecipient.Authority) (basis : ThirdPartyPayment.InternalBasis) :
    ThirdPartyPayment.ThirdPayment offer where
  file := ⟨⟨sales.opening,{costs := 2000},{}⟩,⟨⟨9,10000⟩,authority,none⟩⟩
  payer := "плательщик"
  distinctFromDebtor := by decide
  distinctFromCreditor := by decide
  offer := ⟨.money true,.creditorKnewOrShouldKnow,.absent,false,true⟩
  isMoney := ⟨true,rfl⟩
  internalBasis := basis
private def saleFile : Ledger := {lease with
  claim := {lease.claim with id := "цена",quantity := 12000}
  proposal := {id := "платёж за покупателя",move := ⟨"цена",debtor,owner,"плательщик",t 9 9⟩,route := .agreement false false}}
example :
    owned (fromThirdPayment saleFile (third .authorized .statutoryTransfer)) 9 = .ok (4000,8000) ∧
    owned (fromThirdPayment saleFile (third .unauthorized .statutoryTransfer)) 9 = .ok (12000,0) ∧
    owned (fromThirdPayment saleFile (third .authorized .governedByAgreement)) 9 = .ok (4000,0) ∧
    snapshot (fromThirdPayment saleFile (third .authorized .governedByAgreement)) (t 9 18) =
      .ok (.noEvent,owner,4000,0,8000,0) := by repeat' first | apply And.intro | rfl

/-- В том же журнале дарение или погашение собственного долга плательщика
уменьшают остаток у продавца без перехода требования к плательщику. -/
example :
    owned (fromThirdPayment saleFile (third .authorized
      ThirdPartyPayment.SarbashBasis.agreedGift.internal)) 9 = .ok (4000,0) ∧
    owned (fromThirdPayment saleFile (third .authorized
      ThirdPartyPayment.SarbashBasis.dischargesOwnDebt.internal)) 9 = .ok (4000,0) :=
  ⟨rfl,rfl⟩

private def forward (ds : List (Departure String)) (day := 9) : Except Problem (Option (Obligation String Nat)) := do
  let c ← insuredLease
  ({c with departures := ds} : C).turnover (t day 18) (t day 18) (fun _ n => n)
private def replacement : Departure String := ⟨.turnOverCollections,.otherStatute "специальный порядок",true,.pending⟩
private def filing : Departure String := ⟨.registration,.code "особый режим регистрации",true,.pending⟩
private def vary (ds : List (Departure String)) := insuredLease.map fun c => {c with departures := ds}
example :
    forward [] = .ok (some ⟨owner,insurer,.perform 2000⟩) ∧
    forward [] 12 = .ok none ∧ forward [replacement] = .error .legalBasis ∧
    forward [{replacement with hasReplacement := false}] = .ok none ∧
    forward [replacement,{replacement with hasReplacement := false}] = .error .conflictingRules ∧
    owned (vary [replacement,{replacement with hasReplacement := false}]) = .ok (3000,6000) ∧
    owned (vary [filing]) = .error .legalBasis ∧
    owned (vary [{filing with satisfied := .decided false (t 8 9)}]) = .ok (9000,0) ∧
    owned (vary [{filing with satisfied := accepted}]) = .ok (3000,6000) ∧
    (Basis.inheritance accepted (Key := String) .whole).application .agreementForm [] = .ok .natureOfTransfer ∧
    (Basis.inheritance accepted (Key := String) .whole).application .admissibility [] = .ok .ordinary := by
  repeat' first | apply And.intro | rfl

private def reporting : Except Problem (List (String × String × Content (SupplyAct String)) × Defences.Outcome × String) := do
  let c ← insuredLease
  let f ← c.fileThrough (t 12 18) (t 12 18)
  let chain : Series String String Asset := {base := f}
  let act : Material String := .document "акт оценки ущерба"
  let docs : Inventory String String := {right := f.claim.id,deal := f.proposal.id,requirements := [⟨act,[]⟩]}
  let duties ← (docs.outstanding chain (t 12 18)).mapError Problem.account
  let g : Defences.Ground String String := ⟨"размер ущерба",f.claim.id,debtor,.original,owner,t 9 18,some (t 11 12),true⟩
  let defence ← (Defences.assess chain g insurer (t 12 18)).mapError (fun _ => Problem.legalBasis)
  let payee ← (chain.adviceAt (t 12 18)).mapError Problem.account
  return (duties.map (fun (x : Obligation String (SupplyAct String)) => (x.debtor,x.creditor,x.content)),defence,payee.notifiedPayee)

example :
    reporting = .ok ([(owner,insurer,Content.perform (SupplyAct.mk lease.claim.id leaseFile.proposal.id 6000
      (.document "акт оценки ущерба")))],Defences.Outcome.preserved,insurer) := by rfl

private def secondInstalment (n : Nat) := do
  let firstCase ← insuredLease
  let later := make "С2" insurer 10
  let c ← firstCase.nextOnRetained (t 9 18) (t 9 18) later.proposal (.performance (.insurance true true false false) policy.id)
    (evidence later [cash later "доплата" policy.id n (some n)])
  let previous ← firstCase.atTime (t 9 18) (t 9 18)
  let now ← c.atTime (t 10 18) (t 10 18)
  return (previous.holderBalance,now.holderBalance,now.retained,previous.discharged)
example :
    secondInstalment 2000 = .ok (4000,2000,1000,3000) ∧
    secondInstalment 5000 = .ok (4000,3000,0,3000) := by exact ⟨rfl,rfl⟩

private def heirs : Succession String String Asset := {
  ledger := {acquiring with payments := [pay "до открытия" owner 7 12 1000]}
  event := .inheritance,openingEstablished := accepted,allocatedAtOpening := true
  successors := [⟨"Н1","Анна",.fraction 2 3,.decided true (t 12 9)⟩,⟨"Н2","Борис",.fraction 1 3,.decided true (t 14 9)⟩]}
private def parts (s : Succession String String Asset) (day : Nat) := (s.partition (t day 18)).map fun rows =>
  rows.map (fun x => (x.1.successor,x.2))
example :
    parts heirs 14 = .ok [("Анна",6000),("Борис",3000)] ∧ parts heirs 12 = .error .successionEvidence ∧
    parts {heirs with allocatedAtOpening := false} 14 = .error .identifySuccessors ∧
    parts {heirs with successors := heirs.successors.take 1} 14 = .error .identifySuccessors ∧
    heirs.claimsAt (t 10 18) (t 14 18) [⟨"Н1",pay "в счёт доли Анны" "Анна" 10 14 1000⟩] (fun _ n => n) =
      .ok [⟨debtor,"Анна",.perform 5000⟩,⟨debtor,"Борис",.perform 3000⟩] ∧
    heirs.claimsAt (t 10 18) (t 14 18) [⟨"Н1",pay "умершему" owner 10 14 1000⟩] (fun _ n => n) =
      .error (.account .wrongReceipt) := by repeat' first | apply And.intro | rfl

example :
    let r := pay "платёж" "Анна" 10 12 1000
    let caseFile := {heirs with ledger := {heirs.ledger with payments := r :: heirs.ledger.payments}}
    caseFile.claimsAt (t 10 18) (t 14 18) [] (fun _ n => n) = .error .allocation ∧
    caseFile.claimsAt (t 10 18) (t 14 18) [⟨"Н1",r⟩,⟨"Н2",r⟩] (fun _ n => n) =
      .error (.account .conflict) ∧
    caseFile.claimsAt (t 10 18) (t 14 18) [⟨"Н1",r⟩,⟨"Н1",r⟩] (fun _ n => n) =
      .ok [⟨debtor,"Анна",.perform 5000⟩,⟨debtor,"Борис",.perform 3000⟩] := by
  repeat' first | apply And.intro | rfl

end Obligations.StatutoryTransferExamples
