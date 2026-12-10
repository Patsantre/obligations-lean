import Obligations.SubsidiaryRecourse
import Obligations.SecurityExamples

namespace Obligations.SubsidiaryClaimExamples
open Subsidiary
open Surety (Moment)
private def t (day : Nat) (hour := 24) : Moment := ⟨day,hour⟩
private def yes (day : Nat) := ClaimTransfer.Statutory.Evidence.decided true (t day 0)
private def loan := SecurityExamples.loan
private def r : Ref Nat String := ⟨loan.id,71,1,loan.creditor,loan.debtor,"поручитель"⟩
private def first : Demand Nat String :=
  ⟨r,1,r.creditor,r.principal,t 11 9,t 11 9,0,300000,some (t 13 12)⟩
private def answer (call : Demand Nat String) (lo hi day : Nat) (refused : Bool) : Answer Nat String :=
  ⟨r,call.id,r.principal,r.creditor,t day 10,t day 10,⟨lo,hi⟩,refused⟩
private def refusal := answer first 0 300000 12 true
private def ordinary : Case Nat String := {
  ledger := ⟨r,loan,t 31,[]⟩,basis := .contract r.basis,applies := yes 1,effective := t 1,
  calls := [first],answers := [refusal],completeThrough := t 31}
private def position (c : Case Nat String) (day : Nat) (hour := 24) := c.position (t day hour) (t 31)
private def pos (due opened direct extra : Nat) : Except (Subsidiary.Issue Nat) Position :=
  .ok ⟨due,opened,direct,extra⟩
private def second := {first with id := 2,served := t 21 9,known := t 21 9,offset := 150000,respondBy := none}
private def both := {ordinary with calls := [second,first],answers := [answer second 0 300000 22 true,refusal]}
private def splitReply := {ordinary with answers := [answer first 0 120000 12 true,answer first 120000 200000 12 false]}
example :
    position ordinary 10 = pos 0 0 0 0 ∧ position ordinary 11 = pos 300000 0 0 0 ∧
    position ordinary 12 = pos 300000 300000 0 300000 ∧ position ordinary 14 = pos 150000 150000 0 150000 ∧
    position ordinary 21 = pos 450000 150000 0 150000 ∧ position both 22 = pos 450000 450000 0 450000 ∧
    position both 24 = pos 0 0 0 0 ∧
    position splitReply 13 12 = pos 300000 120000 0 120000 ∧
    position splitReply 13 13 = pos 300000 220000 0 220000 ∧
    position {ordinary with answers := [answer first 0 300000 14 false]} 14 12 = pos 300000 300000 0 300000 ∧
    position {ordinary with calls := [first,first],answers := [refusal,refusal]} 12 = pos 300000 300000 0 300000 ∧
    position {ordinary with calls := [{first with toParty := r.additional}]} 15 = pos 150000 0 0 0 ∧
    position {ordinary with calls := [first,{first with amount := 100000}]} 12 = .error (.conflict 1) := by
  repeat' first | apply And.intro | rfl

private def counter : Surety.Counterclaim Nat String := ⟨20,r.creditor,r.principal,50000,10,true,true⟩
private def resource (pool : Nat) (value : Resource Nat String) : Access Nat String :=
  ⟨r,pool,t 11 0,t 23,t 11 0,value⟩
private def bank := resource 31 (.account 31 30000 40000 (yes 11))
private def offset := resource 20 (.counterclaim counter)
private def withAccess := {ordinary with access := [bank,offset]}
private def payment (id : Nat) (kind : PaymentKind Nat) (n day : Nat) : Payment Nat String :=
  ⟨r,id,if kind matches .additional _ then r.additional else r.principal,r.creditor,kind,n,t day 12,t day 12⟩
private def posted (c : Case Nat String) (xs : List (Payment Nat String)) :=
  {c with ledger := {c.ledger with postings := xs}}
private def terms : Surety.Terms Nat String :=
  {id := r.basis,debtor := r.principal,creditor := r.creditor,surety := r.additional,formation := .writtenOfferAccepted,
   scope := .specified r.debt,effectiveFrom := 1,route := .subsidiary,totalPaymentLimit := some 100000}
private def shortage : Finding Nat := ⟨12322,t 12,t 17,yes 12,25000⟩
example :
    position withAccess 12 = pos 300000 300000 80000 220000 ∧
    position (posted withAccess [payment 41 (.directDebit 31) 20000 12]) 12 = pos 280000 280000 60000 220000 ∧
    position (posted withAccess [payment 42 (.setoff 20) 50000 12]) 12 = pos 250000 250000 30000 220000 ∧
    position {ordinary with access := [{bank with resource := .account 31 0 40000 (yes 11)}]} 12 = pos 300000 300000 0 300000 ∧
    position {ordinary with access := [bank,{offset with pool := bank.pool}]} 12 = pos 300000 300000 50000 250000 ∧
    position {ordinary with access := [bank,{bank with pool := 99}]} 12 = .error (.conflict 31) ∧
    position {withAccess with procedure := .shortfall shortage} 12 = pos 300000 300000 80000 25000 ∧
    position {ordinary with calls := [],procedure := .shortfall shortage} 12 = pos 300000 0 0 0 ∧
    position {ordinary with calls := [],procedure := .replaces shortage} 12 = pos 300000 25000 0 25000 ∧
    withAccess.suretyClaim {terms with route := .agreedOrder} (t 12) (t 31) Prod.mk []
      (some {shortage with fromTime := t 15}) = .ok none ∧
    withAccess.suretyClaim terms (t 12) (t 31) Prod.mk = .ok (some ⟨r.additional,r.creditor,.perform (r.currency,100000)⟩) ∧
    (posted withAccess [payment 45 (.additional 17) 40000 12]).suretyClaim terms (t 12) (t 31) Prod.mk =
      .ok (some ⟨r.additional,r.creditor,.perform (r.currency,60000)⟩) := by
  repeat' first | apply And.intro | rfl

private def sale : Sale String String := ⟨"поставщик","покупатель","оборудование",10000⟩
private def bill := Security.Installments.ofSale sale 47 1 [⟨10,10000⟩] [] (by decide)
private def sr : Ref Nat String := ⟨47,72,1,sale.seller,sale.buyer,"дополнительный должник"⟩
private def pay (id amount day : Nat) : Payment Nat String :=
  ⟨sr,id,sr.additional,sr.creditor,.additional 3,amount,t day 12,t day 12⟩
private def supply : Case Nat String := {
  ledger := ⟨sr,bill,t 31,[pay 1 4000 15,pay 2 6000 18]⟩,basis := .contract sr.basis,applies := yes 1,
  effective := t 1,calls := [⟨sr,1,sr.creditor,sr.principal,t 11,t 11,0,10000,none⟩],
  answers := [⟨sr,1,sr.principal,sr.creditor,t 12,t 12,⟨0,10000⟩,true⟩],completeThrough := t 31}
private def call : SecondaryCall Nat String := ⟨sr,3,sr.creditor,sr.additional,t 13,t 13,10000,yes 13⟩
private def objection : Objection Nat String :=
  ⟨sr,8,sr.principal,sr.additional,t 10,t 20,yes 20,⟨7000,10000⟩⟩
private def file : InternalFile Nat String :=
  {completeThrough := t 31,calls := [call],objections := [objection,objection]}
private def warning (day : Nat) : Warning Nat String :=
  ⟨sr,call.id,sr.additional,sr.principal,t day,yes day⟩
private def suit : Suit Nat String := ⟨sr,call.id,sr.creditor,sr.additional,t 14,some (t 17),none⟩
private def notified := {file with warnings := [warning 14]}
private def lawsuit := {notified with suits := [suit]}
private def joined := {file with suits := [{suit with joined := some (sr.principal,t 14,yes 14)}]}
private def ordinaryBack : InternalBasis Nat String := .regress (.contract 91) (yes 1)
private def supplySurety : Surety.Terms Nat String := {terms with
  id := sr.basis,debtor := sr.principal,creditor := sr.creditor,surety := sr.additional,scope := .specified sr.debt}
private def review (f := file) (basis := ordinaryBack) (day := 22) := supply.internal f basis (t day) (t 30)
private def back (kind : InternalKind) (paid openAmount defence returned due : Nat) : Except (Subsidiary.Issue Nat) InternalPosition :=
  .ok ⟨kind,paid,openAmount,defence,returned,due⟩
private def refund : ReturnPayment Nat String := ⟨sr,9,sr.principal,sr.additional,t 21,t 21,1000⟩
example :
    position supply 15 = pos 6000 6000 0 6000 ∧ position supply 18 = pos 0 0 0 0 ∧
    review file ordinaryBack 16 = back .regress 4000 4000 0 0 4000 ∧
    review = back .regress 10000 10000 3000 0 7000 ∧
    review notified = back .regress 10000 0 0 0 10000 ∧
    review {file with warnings := [warning 16]} = back .regress 10000 4000 0 0 10000 ∧
    review lawsuit = back .regress 10000 10000 3000 0 7000 ∧
    review joined = back .regress 10000 0 0 0 10000 ∧
    review {file with suits := [{suit with joined := some (sr.principal,t 18,yes 18)}]} = back .regress 10000 10000 3000 0 7000 ∧
    review {file with returned := [refund,refund]} = back .regress 10000 10000 3000 1000 6000 ∧
    review notified (.surety supplySurety) = back .transferred 10000 10000 3000 0 7000 ∧
    supply.internalDuty {file with returned := [refund]} ordinaryBack (t 22) (t 30) Prod.mk =
      .ok (some ⟨sr.principal,sr.additional,.perform (sr.currency,6000)⟩) := by
  repeat' first | apply And.intro | rfl

example :
    {supply with basis := .contract 999}.internal file ordinaryBack (t 22) (t 30) = .error .scope ∧
    review file (.surety {supplySurety with totalPaymentLimit := some 9500}) = .error .allocation ∧
    supply.internal file (.surety {supplySurety with totalPaymentLimit := some 10500}) (t 22) (t 30)
      [⟨99,14,.principal,1000,some sr.basis⟩] = .error .allocation ∧
    review notified (.surety {supplySurety with route := .agreedOrder}) =
      back .transferred 10000 10000 3000 0 7000 := by
  repeat' first | apply And.intro | rfl

end Obligations.SubsidiaryClaimExamples
