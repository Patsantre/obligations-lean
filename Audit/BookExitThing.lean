import Audit.IndividualThingConsistency
import Obligations.SaleLifecycle
import Audit.BookExitNew
import Audit.BookExit
namespace Obligations.Audit.BookExit
open Consistency Composition Discharge
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {P : Type} [DecidableEq P]
variable (a : Account P)

open Damages IndividualDelivery

def convey : Right → String → Option (SaleAct String)
  | .real .ownership, item => some (.transferOwnership item)
  | _,_ => none

def buyerClaim (buyer : P) (formed : Nat) : Claim String P (SaleAct String) :=
  let item := (fresh a).duty
  let sale : Sale P String := ⟨a.key.debtor,buyer,item,a.due⟩
  let r : Ref String P := ⟨a.key.contract,item,"непередача",a.key.debtor,buyer,t a 6⟩
  let m : PerformanceAfterLiability.Matter String P (SaleAct String) := {
    contract := r.contract,principalDuty := r.duty,performance :=
      sale.deliveryCase (t a 5).day (t a 8).day .pending ⟨True,False,False⟩ (fun _ => False) False,
    breach := ⟨r,.liable⟩,failure := .total,understood := yes a,coversPerformance := yes a,
    file := {ref := r,market := {place := "Москва",currency := "RUB"},completeThrough := t a 9,
             heads := []},
    sanction := {ref := r,currency := "RUB",incident :=
      ⟨r.duty,r.debtor,buyer,.contract,fun _ => some a.due,fun _ => .liable⟩,throughDay := (t a 8).day}}
  {thing := item,right := .real .ownership,matter := m,arose := .exact (t a formed) (t a formed),
   applicable := yes a,substituteHeads := [],substitutePayments := []}

variable (rival : P)
def race : PriorityPair String P (SaleAct String) :=
  let x := buyerClaim a a.key.creditor 2
  let y := buyerClaim a rival 4
  ⟨{thing := (fresh a).duty,debtor := a.key.debtor,completeThrough := t a 9,initial := .debtor,
    claims := [x,y],filings := []},x,y,convey,t a 2,t a 4⟩

def raceAt : Assessment (PriorityPair String P (SaleAct String)) Unit :=
  ⟨race a rival,t a 8,t a 9,()⟩

def raceLaw :=
  let m := IndividualThingConsistency.model String P (SaleAct String)
  m.admissible (raceAt a rival) ∧ ∃ x, Witness m (raceAt a rival) x ∧
    x.1 = a.key.creditor ∧ ¬x.2 false

theorem race_exact : raceLaw a rival ↔ (race a rival).supported (t a 8) (t a 9) := by
  refine ⟨fun h => h.1,fun v => ?_⟩
  obtain ⟨x,w⟩ := IndividualThingConsistency.thing_realizable (raceAt a rival) v
  exact ⟨v,x,w,w.1.1,w.1.2.2⟩

end Obligations.Audit.BookExit
