import Audit.FormationHolder
import Audit.FormationTests

namespace Obligations.Audit.FormationTransferTests
open FormationTransfer FormationTests ClaimTransfer ClaimTransfer.Future
open Surety (Moment)
open CreditMoneyRegistry (Reading)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def deal : Deal String String String :=
  {id := "цессия",assignor := sale.seller,assignee := "фонд",agreed := ⟨1,0⟩,
   description := {selection := .each,contract := some "продажа",category := some "станок"},
   clock := .notBefore ⟨9,1⟩}

def wire (id : String) (day : Nat) (who : String) (n : Nat) :=
  Entry.mk "цена" id (Moment.mk day 0)
    (Posting.pay (Key := String) ⟨sale.buyer,who,"RUB",n,false⟩)

def terms : TermsFor String :=
  {category := sale.item,exercise := {maturity := .fixed ⟨7,7,by decide⟩},
   deal,deferred := some ⟨9,1⟩,
   entries := {register := ⟨⟨11,0⟩,[],[]⟩,
                 payments := [wire "часть" 9 sale.seller 3,wire "остаток" 10 deal.assignee 2]}}

def link : Link String := ⟨invoice,terms⟩
def missing := {terms with entries := {terms.entries with payments := []}}
def other := {terms with deal := {deal with assignee := "банк"}}

theorem timeline :
    reconcile invoice terms ⟨9,0⟩ 2 =
      some ⟨.awaitingTransfer,sale.seller,2,0,3,false⟩ ∧
    reconcile invoice terms ⟨9,1⟩ 2 =
      some ⟨.identified .futureAtOrigin ⟨9,1⟩,deal.assignee,2,0,3,true⟩ ∧
    reconcile invoice terms ⟨10,0⟩ 0 =
      some ⟨.identified .futureAtOrigin ⟨9,1⟩,deal.assignee,0,0,5,true⟩ :=
  ⟨rfl,rfl,rfl⟩

theorem portion :
    reconcile invoice {terms with limits := {scope := {principal := .amount 1}}} ⟨9,1⟩ 2 =
      some ⟨.identified .futureAtOrigin ⟨9,1⟩,deal.assignee,1,1,3,true⟩ := rfl

theorem earlier :
    (right invoice terms).kind ⟨2,0⟩ = .futureAtOrigin ∧
    (right invoice terms).kind ⟨3,0⟩ = .existing ∧
    (right invoice terms).kind ⟨4,0⟩ = .existing ∧
    read invoice terms ⟨2,0⟩ = none := ⟨rfl,rfl,rfl,rfl⟩

theorem portfolio (s : Reading) : check file s days [link] = true := by
  cases s <;> rfl

theorem conflicts :
    check file .designated days [link,⟨invoice,other⟩] = false ∧
    check file .whole days [⟨invoice,missing⟩] = false ∧
    ready invoice {terms with deferred := none} ⟨9,0⟩ = false ∧
    ready invoice {terms with category := "автомобиль"} ⟨9,0⟩ = false :=
  ⟨rfl,rfl,rfl,rfl⟩

def next (u : TermsFor String) := do
  let snap ← u.deal.atTime (right invoice u) u.entries ⟨10,0⟩ ⟨10,0⟩ u.limits
  let some f := snap.file | throw Problem.differentSource
  let r ← (right invoice u).acquired f
  return (r.arose,r.available,r.claim.creditor,r.claim.quantity,r.kind ⟨9,0⟩,r.kind ⟨9,1⟩)

theorem acquisition :
    next terms = .ok (⟨3,0⟩,⟨9,1⟩,deal.assignee,2,.futureAcquisition,.existing) ∧
    next {terms with limits := {scope := {principal := .amount 1}}} =
      .ok (⟨3,0⟩,⟨9,1⟩,deal.assignee,1,.futureAcquisition,.existing) := ⟨rfl,rfl⟩

def fresh : FormationClaims.Question String := ⟨deal.assignee,sale.buyer,.perform 2⟩

theorem after :
    ∃ x, reconcile invoice terms ⟨9,1⟩ 2 = some x ∧
      reply invoice x (fun _ => defence false invoice.target ⟨9,1⟩) fresh ∧
      ¬ reply invoice x (fun _ => defence false invoice.target ⟨9,1⟩) (request 2) := by
  refine ⟨_,timeline.2.1,?_,?_⟩
  · simp [reply,FormationClaims.accepts,amount,fresh,invoice,Formation.price,deal,sale,
      defence,FormationClaims.Defence.current,SeveralDebtors.ClaimFacts.PassesTwoChecks,Option.elim]
  apply previous <;> first | rfl | decide

end Obligations.Audit.FormationTransferTests
