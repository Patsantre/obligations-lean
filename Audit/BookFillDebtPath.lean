import Audit.BookFillPriceTests
import Audit.BookFillPriorityTests
import Audit.BookCashEstateJoint
import Audit.BookCashContract
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open ClaimTransfer DebtAssumption
variable {P : Type} [DecidableEq P]

structure DebtPath (P : Type) where
  id : String
  debtor : P
  holder : P
  opening : Moment
  amount : Nat
  change : BookCash.Shift String P
  running : Running String P amount
  decision : Decision
  effective : Moment
  estate : BookCash.Estate String P


variable (path : DebtPath P) (price : BookDeposit.Ledger P) (j : BookCash.Attempt String P)
local notation "U" => path.change
local notation "E" => path.estate
local notation "B" => path.running
local notation "D" => path.decision
def mature (t : Moment) : ExerciseTerms := {maturity := .fixed ⟨t.day,t.day,Nat.le_refl _⟩}

def pathAgreement : Agreement String P :=
  ⟨⟨path.id,path.id,(U).id,(U).id,path.holder,path.debtor,(U).incoming⟩,
    (U).signers,(U).business,.ordinary,(U).notBefore⟩

def pathFacts : DebtAssumption.Facts String P :=
  let v := pathAgreement path
  {completeThrough := (U).known,assents := v.simultaneous (U).signed,
   messages := ((U).consent.map v.directConsent).toList}

def pathSource : DebtAssumption.Source String P Unit :=
  {contract := path.id,claim := ⟨path.id,path.debtor,path.holder,(),path.amount,true,.ordinary⟩,
   exercise := mature path.opening,time := path.opening,includeOpening := false,through := (U).cut}

def pathFile : DebtAssumption.File String P Unit :=
  ⟨pathSource path,pathAgreement path,pathFacts path,(U).journal,none,[],fun _ => none⟩

def decisionInput : DebtAssumptionConsistency.History String P :=
  ⟨pathAgreement path,pathFacts path,(U).signed,(U).consent,none⟩

def defenceInput : AssumedDefenceConsistency.History String P Unit :=
  ⟨pathFile path,⟨(U).counter,path.holder,path.debtor,(),(U).amount,true,.ordinary⟩,B,D,path.effective⟩

def actInput : AssumedActConsistency.History String P Unit String :=
  ⟨pathFile path,B,D,⟨(pathAgreement path).ref,(U).excluded⟩,
    ⟨path.id,path.id,(U).act,⟨path.debtor,path.holder,(U).content⟩,(U).due,(U).performed⟩⟩

def estateInput : StatutoryDebtConsistency.History String P Unit :=
  let prior := pathSource path
  let next := {prior with claim := {prior.claim with debtor := (U).incoming,quantity := (B).account.remaining}, time := (U).cut,through := (E).cut}
  let event := ClaimTransfer.Statutory.Evidence.decided true (E).occurred
  let acceptance := ClaimTransfer.Statutory.Evidence.decided true (E).accepted
  let ledger : StatutoryDebt.Case String P Unit :=
    {ref := ⟨path.id,path.id,(E).event,(U).incoming,path.holder,(E).occurred⟩,
     debt := next,ground := .inheritance event event acceptance [⟨(E).heir,acceptance,(E).value⟩],
     establishedThrough := (E).known,
     journal := (E).payments.map fun y =>
       ⟨path.id,y.id,y.time,.external ⟨(E).heir,path.holder,(),y.amount,.principal⟩⟩,
     otherEstatePayments := (E).other.map fun y => ⟨(E).event,y.id,y.time,((E).heir,y.amount)⟩}
  ⟨ledger,(E).heir,(E).value,(E).accepted⟩

def attemptInput : ContractTransferConsistency.History String P Unit :=
  let t := snapshot price
  let k := price.contract
  let ag : Agreement String P := ⟨⟨k,k,j.id,j.id,price.seller,price.buyer,j.incoming⟩,
    .debtors,⟨false,false,false⟩,.ordinary,none⟩
  let duty : ContractTransfer.Duty String P Unit :=
    {source := {contract := k,claim := ⟨k,price.buyer,price.seller,(),(BookDeposit.totals price).due,true,.ordinary⟩,
                exercise := mature t,time := t,through := t}}
  let credit : ContractTransfer.Credit String P Unit :=
    {origin := ⟨⟨j.credit,price.seller,price.buyer,(),j.quantity,true,.ordinary⟩,k,j.credit,t,t,mature t,none⟩}
  let book : ContractTransfer.Case String P Unit :=
    {source := ⟨k,price.buyer,price.seller,t,[credit],[duty],[]⟩,agreement := ag,
     facts := {completeThrough := t,assents := ag.simultaneous t},
     history := {register := {completeThrough := t}}}
  ⟨book,⟨.noConsent,.originalOnly,some t,none,false⟩,t⟩

end Obligations.Audit.BookFill
