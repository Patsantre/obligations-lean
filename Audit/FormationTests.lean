import Audit.FormationCase
import Audit.CreditMoneyLifeTests

namespace Obligations.Audit.FormationTests
open Formation FormationCheck FormationHistory FormationCase FormationClaims
open CreditMoneyLifeTests (duty slice early silent)
open CreditMoneyRegistry (Reading)
open Discharge

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def sale : Sale String String := ⟨"продавец","покупатель","станок",5⟩
def invoice := price sale "продажа" "цена" ⟨3,0⟩
  (.decided true ⟨5,0⟩) (.decided true ⟨5,0⟩)
def rent : Origin String :=
  ⟨(duty "аренда" 1).target,5,.agreement .create,⟨1,0⟩,⟨1,0⟩,
    .decided true ⟨1,0⟩,.decided true ⟨1,0⟩⟩
def bill : Duty String String :=
  let plan : Security.Installments String String :=
    ⟨"цена","покупатель","продавец",4,5,[⟨7,5⟩],by decide,[]⟩
  ⟨{schedule := Delay.Schedule.ofInstallments "продажа" "просрочка" plan 8 ⟨12,0⟩},true⟩
def part := {BatchCounterCreditTests.cash 9 0 3 with target := invoice.target}
def rest := {BatchCounterCreditTests.cash 10 3 5 with target := invoice.target,id := "остаток"}
def middle := slice 9 [bill] [part]
def paid := slice 10 [bill] [rest,part]
def days := [early,middle,paid,silent]
def file := [rent,invoice]

theorem paidHistory (s : Reading) (d : Defences String) :
    ∃ out reply, consistent file s days d out reply := by
  apply (FormationCase.exact ..).mp
  cases s <;> rfl

theorem gaps :
    problem [rent] days invoice.target = some .missing ∧
    problem [rent,{invoice with happened := .pending}] days invoice.target = some .unknown ∧
    problem [rent,{invoice with happened := .decided true ⟨10,0⟩}] days invoice.target = some .unknown ∧
    problem [rent,{invoice with happened := .decided true ⟨2,0⟩}] days invoice.target =
      some .prematureEvidence ∧
    problem [rent,{invoice with qualifies := .decided false ⟨8,0⟩}] days invoice.target =
      some .rejected := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem referencesOnly :
    problem [rent,{invoice with ground := .lawAlone}] days invoice.target = some .rejected ∧
    problem [rent,{invoice with ground := .agreement .modify}] days invoice.target = some .rejected ∧
    problem [rent,{invoice with ground := .agreement .terminate}] days invoice.target = some .rejected :=
  ⟨rfl,rfl,rfl⟩

theorem identityChecks :
    problem [rent,{invoice with principal := 6}] days invoice.target = some .principal ∧
    problem [rent,invoice,invoice] days invoice.target = none ∧
    problem [rent,invoice,{invoice with principal := 6}] days invoice.target = some .competing ∧
    check file .designated [early] = false := ⟨rfl,rfl,rfl,rfl⟩

def lateStart := [slice 3 [] [],middle,paid,silent]
theorem openingIsNotEnough :
    CreditMoneyLifeSeries.check .designated lateStart = true ∧
    problem file lateStart invoice.target = some .earlierGap ∧
    check file .designated lateStart = false ∧
    problem [rent,{invoice with arose := ⟨5,0⟩}] days invoice.target = some .beforeOpening :=
  ⟨rfl,rfl,rfl,rfl⟩

def defence (plea : Bool) : Defences String :=
  fun _ _ => ⟨⟨True,True,False⟩,if plea then some .limitationPleaded else none⟩

def request (n : Nat) : Question String := ⟨sale.seller,sale.buyer,.perform n⟩

theorem personal :
    answer (defence false) invoice.target ⟨9,0⟩ 2 (request 2) ∧
    ¬ answer (defence true) invoice.target ⟨9,0⟩ 2 (request 2) ∧
    ¬ answer (defence false) invoice.target ⟨9,0⟩ 2 (request 5) ∧
    ¬ answer (defence false) invoice.target ⟨10,0⟩ 0 (request 0) := by
  simp [answer,accepts,defence,Defence.current,request,invoice,price,sale,
    SeveralDebtors.ClaimFacts.PassesTwoChecks,SeveralDebtors.PersonalEvent.apply,Option.elim]

theorem reversed :
    let wrong := {invoice with target :=
      {invoice.target with debtor := sale.seller,creditor := sale.buyer}}
    check [rent,wrong] .designated days = false ∧
    problem [rent,wrong] days invoice.target = some .missing := ⟨rfl,rfl⟩

theorem shared (s : Reading) :
    ∃ out, consistent file s days (defence false) out (answer (defence false)) ∧
      consistent file s days (defence true) out (answer (defence true)) := by
  obtain ⟨out,_,w⟩ := paidHistory s (defence false)
  exact ⟨out,assemble _ _ _ _ _ w.1,assemble _ _ _ _ _ w.1⟩

theorem remaining (s : Reading) :
    ∃ v w, CreditMoneyLifeSeries.run s none (CreditMoneyLife.State.waiting (k := invoice.target))
      days = some [.waiting,.live v (fun _ => ⟨3,2,0⟩),.live w (fun _ => ⟨2,0,0⟩),.archived] := by
  cases s <;> exact ⟨_,_,rfl⟩

end Obligations.Audit.FormationTests
