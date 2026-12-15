import Audit.EarnestConsistency
import Audit.SecurityFundConsistency
import Audit.ParagraphReview

namespace Obligations.Audit.BookDeposit
open Consistency Composition EarnestMoney EarnestMoney.Settlement
open Surety (Moment)
variable {P : Type} [DecidableEq P]

structure Plan where
  clauseId : String
  fundId : String
  agreement : String
  paid : Nat
  cash : Nat
  evidence : Evidence
  instructions : List (String × Nat)

structure Ledger (P : Type) where
  buyer : P
  seller : P
  contract : String
  price : Nat
  cut : Moment
  plan : Plan

variable (l : Ledger P)

def stamp (i : Nat) : Moment := ⟨l.cut.day,l.cut.withinDay + i⟩

def clause : Payment String P :=
  ⟨l.contract,"RUB",l.buyer,l.seller,stamp l 1,l.plan.paid,.underClause⟩

def file : File String P :=
  {contract := l.contract,giver := l.buyer,taker := l.seller,cash := "RUB",purpose := .price,
   evidence := l.plan.evidence,payments := [(l.plan.clauseId,clause l)]}

def assessment (side : Bool) (loss : Nat) : Assessment (EarnestConsistency.History String P) Unit :=
  ⟨⟨file l,stamp l 1,l.plan.paid,side,loss⟩,stamp l 2,stamp l 2,()⟩

def secured := l.plan.paid != 0 && l.plan.evidence.meaningAt (stamp l 2) == .earnest

def qualification : Qualification String P :=
  ⟨if l.plan.paid = 0 then .noPayment else if secured l then .earnest else .advance,
   l.plan.paid,l.plan.evidence.writtenAt (stamp l 2),
   if secured l then some l.contract else none,
   if secured l then some ⟨l.contract,l.buyer,l.seller,.price,.both⟩ else none⟩

/-- Последствия отдельной гипотезы о неисполнении. В выписку об оплате цены
они не проводятся. -/
def failure (side : Bool) (loss : Nat) :=
  if secured l then some (distribute side l.plan.paid l.plan.paid l.plan.paid,loss - l.plan.paid)
  else none

def priceLaw :=
  (file l).assessThrough (stamp l 1) (stamp l 2) = .ok (qualification l) ∧
  ∀ side loss, Witness EarnestConsistency.model (assessment l side loss)
    (qualification l,failure l side loss)

theorem price_read (distinct : l.buyer ≠ l.seller) : priceLaw l := by
  have clock : (stamp l 2).before (stamp l 1) = false := by simp [stamp,Moment.before]; omega
  have entry : (file l).book (stamp l 1) = .ok [clause l] := by
    have self : (stamp l 1).before (stamp l 1) = false := by simp [Moment.before]
    simp [File.book,file,clause,self,bind,Except.bind,pure,Except.pure,forIn,List.forIn,List.forIn.loop]
  have amount : ((file l).issued [clause l]).foldl (fun n r => n+r.amount) 0 = l.plan.paid := by
    by_cases h : 0 < l.plan.paid
    · simp [File.issued,file,clause,h]
    · have zero : l.plan.paid = 0 := by omega
      simp [File.issued,file,clause,zero]
  have read : (file l).assessThrough (stamp l 1) (stamp l 2) = .ok (qualification l) :=
    (file l).priceAssessment _ _ _ _ clock entry amount distinct rfl
  refine ⟨read,fun side loss => ?_⟩
  obtain ⟨⟨q,d⟩,w⟩ := EarnestConsistency.earnest_realizable (assessment l side loss)
    ⟨clock,distinct,rfl,_,entry,amount⟩
  have eq : q = qualification l := w.2 () () (.recorded _) read
  have out : d = failure l side loss := by
    apply w.2 () () (.settlement _)
    refine ⟨qualification l,read,?_⟩
    let v := qualification l
    change (if v.security.isSome then
      let award := (Penalty.Decision.mk v.paid v.paid v.paid).compensation .offset loss
      some (distribute side v.paid v.paid award.penalty,award.damages)
      else none) = failure l side loss
    cases h : secured l <;> simp [v,qualification,failure,h,assessment,Penalty.Decision.compensation]
  rw [eq,out] at w
  exact w

end Obligations.Audit.BookDeposit
