import Audit.BookCashEarly
import Audit.BookCashJoint
import Audit.BookRevaluationTests
import Audit.ThirdPartyBookTests

namespace Obligations.Audit.BookCashTests
open Consistency Composition BookRevaluation BookReadings BookWireTests BookUseTests
open BookCurrencyWindowTests BookPaymentLiabilityTests BookSanctionTests BookLossTests
open BookLossReviewTests PaymentAllocation BookCash

def d := let g := BookRevaluationTests.g
  {g with interest := {g.interest with accrual := ⟨some 2,some 4,7,7⟩}}

def cash : Cash sales Unit Nat :=
  ⟨⟨.first,"получатель",{basis := .simplePaperFromAgent,identityProvedOn := some 2}⟩,
    ⟨⟨2,1500⟩,.unauthorized,some ⟨⟨3,1000⟩,by decide,by decide⟩⟩,
    "плательщик",by decide,by decide,
    ⟨.money true,.creditorKnewOrShouldKnow,.absent,false,true⟩,⟨true,rfl⟩,
    .independentUncompensatedInterest,none,false,"документ","наличные","событие",
    ThirdPartyBookTests.standards (some 3),⟨True,False,False⟩,.limitationPleaded⟩

def a := (before d cash).toOption.get (by rfl)
def z := (BookCash.insert d cash a).toOption.get (by rfl)
def days := (journal d cash z).toOption.get (by rfl)

example : (days 2).debts .first = ⟨0,0,3000,0⟩ ∧
    (days 3).debts .first = ⟨0,0,2000,0⟩ ∧
    (days 4).debts .first = ⟨0,0,2000,0⟩ := ⟨rfl,rfl,rfl⟩

theorem admitted : BookCash.inputs d cash a z days := by
  refine ⟨rfl,rfl,rfl,by decide,by decide,rfl,rfl,rfl,scope,period,?_,?_,applicable false false,BookLossReviewTests.aligned,
    rfl,rfl,original⟩
  · intro i
    cases i <;> rfl
  · exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      rfl,rfl,.inr ⟨16,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩


theorem simultaneous : ∃ x, Witness (BookCash.model d cash a z days) (date d) x ∧
    x.2.money.received.credited = 1000 ∧ x.2.money.third.acquiredPrincipal = 1000 ∧
    x.1.claims.interest = .ok 7 ∧ x.1.sanctions.combined = some ⟨7,16,7⟩ := by
  have valid : conditions d days := admitted.2.2.2.2.2.2.2.2
  obtain ⟨x,v,pick⟩ := (BookCash.extend d cash a z days admitted (some 16)).mpr
    ((BookSanctions.filed _ valid.2.2.2.1 (doc := doc 16) rfl rfl _).mpr rfl)
  have all := laws d cash a z days x v
  have rights := (all .rights).1
  have interest := (all (.civil .interest (by intro h; cases h))).1.1
  have combined := ((BookSanctions.witness_iff ..).mp
    (all (.civil .sanction (by intro h; cases h))).1).2 .combined
  simp only [BookSanctions.law,pick] at combined
  refine ⟨x,v,rights.1,rights.2.2.2.2.2,?_,combined.1⟩
  rw [interest]; rfl

def missing := {cash with handover := {cash.handover with reachedSeller := none}}
def initial := (before d missing).toOption.get (by rfl)
example : (payment d missing).amount = 0 ∧ BookCash.insert d missing initial = .ok initial ∧
    journal d missing initial = .ok BookRevaluationTests.days := ⟨rfl,no_credit d missing initial rfl,rfl⟩

def refusalCase : Refusal := ⟨0,.betweenBusinesses none,true⟩

theorem separate : isolated d cash days refusalCase :=
  ⟨by decide,by decide,by decide,rfl,rfl,by decide⟩

example : ∃ x o, Witness (BookCash.model d cash a z days) (date d) x ∧
    refusalLaw d days refusalCase o ∧ o.stillDue = true ∧ o.reviewRefusal = true ∧
    EarlyPerformanceConsistency.early.gap (hearing d refusalCase) .breachOfGoodFaith ∧
    x.1.sanctions.choice = some 16 := by
  have valid : conditions d days := admitted.2.2.2.2.2.2.2.2
  obtain ⟨x,o,v,h,e⟩ := (with_refusal d cash a z days refusalCase admitted separate (some 16)).mpr
    ((BookSanctions.filed _ valid.2.2.2.1 (doc := doc 16) rfl rfl _).mpr rfl)
  exact ⟨x,o,v,h,h.2.1.mpr ⟨by decide,separate.2.2.2.2.2⟩,h.2.2.mpr rfl,rfl,e⟩

def sameDay : Cash sales Unit Nat :=
  {cash with handover := ⟨⟨1,500⟩,.unauthorized,some ⟨⟨1,500⟩,by decide,by decide⟩⟩}
def prior := (before d sameDay).toOption.get (by rfl)
def posted := (BookCash.insert d sameDay prior).toOption.get (by rfl)

example : (prior.debts .first).principal = 2000 ∧
    (posted.debts .first).principal = 1500 ∧
    (journal d sameDay posted).map (fun xs => ((xs 2).debts .first).principal) = .ok 2000 :=
  ⟨rfl,rfl,rfl⟩

end Obligations.Audit.BookCashTests
