import Audit.BookDatedPlan
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests BookSanctionTests
open PersonalLiquidationConsistency (Sequence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def title (d : Distribution) :=
  ∃ acct, TitleOK limited d provedIV endDate enteredIV acct ∧
    sameDocument limited d provedIV endDate enteredIV ∧
    pathLink continued limited d provedIV 5 endDate enteredIV examined

theorem byBalance (d s : Distribution) (h : d.remaining.surety = s.remaining.surety) :
    title d ↔ title s := by
  rcases d with ⟨_,_,_,_,i⟩
  rcases s with ⟨_,_,_,_,j⟩
  change i = j at h
  subst j
  constructor <;> rintro ⟨a,v,b,c⟩ <;>
    exact ⟨a,⟨v.source,v.signed,v.complete,v.earlier,v.receiptAfter,v.receiptBefore,v.possible,
      v.paid,v.rivalDeal,v.rivalLater,v.paymentAfter,v.paymentLater,v.positive,
      v.registration,v.posted,v.risk⟩,b,c⟩

def lowSale := allocation decrease 300

def accountLow : BookFill.Collection String String lowSale :=
  ((titleFile limited lowSale provedIV endDate caseIV).atTime caseIV.received).toOption.get (by rfl)

theorem basicLow : TitleOK limited lowSale provedIV endDate caseIV accountLow := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,(by intro t h; cases h),by decide,by decide,rfl,rfl,rfl,by decide,?_,by rfl,?_⟩
  · refine ⟨rfl,rfl,rfl,by decide,by decide,by decide,rfl,?_,_,_,by rfl,by rfl,by rfl⟩
    intro e mem
    cases mem
  apply AssignmentRiskConsistency.admissible_of_result _ _ _ _ (by rfl)

theorem registeredLow : TitleOK limited lowSale provedIV endDate enteredIV accountLow := by
  refine {basicLow with registration := ?_}
  refine ⟨rfl,rfl,rfl,by decide,by decide,by decide,rfl,?_,_,_,by rfl,by rfl,by rfl⟩
  intro e mem _
  change e ∈ [registerIV] at mem
  simp at mem
  subst e
  rfl

theorem lowTitle : title lowSale :=
  ⟨accountLow,registeredLow,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    ((reviewed limited lowSale provedIV 5 endDate enteredIV examined).toOption.join.get (by rfl)),
    rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullTitle : title partialSale :=
  ⟨accountMinor,registeredMinor,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    ((reviewed limited partialSale provedIV 5 endDate enteredIV examined).toOption.join.get (by rfl)),
    rfl,rfl,rfl,rfl,rfl,rfl⟩

variable (part objected intact yes : Bool) (seq : Sequence)
def realized (e : Edit) (cash : Nat) :=
  ∃ a acct, linked105 part objected intact yes seq e cash a acct

theorem down105 : realized part objected intact yes seq decrease 300 :=
  ⟨⟨some 2,some 3,3,3⟩,accountLow,certify _ _ _ _ _ _ _ _ _ ⟨rfl,rfl,rfl⟩
    (by decide) registeredLow rfl (by
      obtain ⟨_,_,_,path⟩ := lowTitle
      exact path)⟩

theorem up105 (cash : Nat) (bound : cash ≤ 2000) :
    realized part objected intact yes seq increase cash := by
  have eq : (allocation increase cash).remaining.surety = partialSale.remaining.surety := by
    change 1000 - (cash - 2000) = 1000
    omega
  obtain ⟨acct,v,m,h⟩ := (byBalance _ _ eq).mpr fullTitle
  exact ⟨⟨some 2,some 4,5,5⟩,acct,certify _ _ _ _ _ _ _ _ _ ⟨rfl,rfl,rfl⟩
    (by change cash < 3000; omega) v m h⟩

theorem noFraction (cash : Nat) :
    ¬ realized part objected intact yes seq fractional cash := by
  rintro ⟨a,acct,_,_,_,z,h⟩
  exact (gap cash).2 ⟨a,z,_,h⟩

end Obligations.Audit.BookEarlySale
