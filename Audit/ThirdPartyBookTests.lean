import Audit.ThirdPartyClaims

namespace Obligations.Audit.ThirdPartyBookTests
open Consistency RecipientPayment ThirdPartyPayment DesignatedPayment PaymentAllocation
open ThirdPartyReceipt ThirdPartyClaims ProperPerformanceConsistency

def sales : Sales Nat String Nat :=
  ⟨"продавец","покупатель",⟨1,7,120,8,.unsecured⟩,⟨2,8,120,8,.unsecured⟩,by decide⟩
def tender : Tender sales :=
  ⟨.first,"получатель",{basis := .simplePaperFromAgent,identityProvedOn := some 8}⟩
def paid (basis : SarbashBasis) (auth : ProperRecipient.Authority) : ThirdPayment tender where
  file := ⟨⟨sales.opening,{costs := 2000},{}⟩,
    ⟨⟨9,10000⟩,auth,some ⟨⟨11,7500⟩,by decide,by decide⟩⟩⟩
  payer := "плательщик"
  distinctFromDebtor := by decide
  distinctFromCreditor := by decide
  offer := ⟨.money true,.creditorKnewOrShouldKnow,.absent,false,true⟩
  isMoney := ⟨true,rfl⟩
  internalBasis := basis.internal

def file (day : Nat) (basis : SarbashBasis := .independentUncompensatedInterest)
    (auth : ProperRecipient.Authority := .unauthorized) : File tender :=
  ⟨⟨paid basis auth,basis⟩,day,none,false,31,32,33⟩

theorem amounts :
    (gross (file 10),amount (file 10)) = (0,0) ∧
    (gross (file 11),amount (file 11)) = (7500,5500) ∧
    (gross (file 11 .independentUncompensatedInterest .authorized),
      amount (file 11 .independentUncompensatedInterest .authorized)) = (10000,8000) ∧
    amount (file 11 .agreedGift) = 0 ∧ amount (file 11 .dischargesOwnDebt) = 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

abbrev Standard := ProperPerformance.Standards Unit Nat AmountOnDay
def standards (deadline : Option Nat) : Standard :=
  ⟨fun _ n => deadline = some n,fun _ _ => False,fun cash n => cash.day ≤ n⟩

def assessment (deadline : Option Nat) (expired : Prop) :
    Assessment (ThirdPartyClaims.History tender Unit Nat) Unit :=
  ⟨⟨file 11,standards deadline,⟨True,expired,False⟩,.limitationPleaded⟩,⟨11,0⟩,⟨11,0⟩,()⟩

def demand : Query String Nat := ⟨"плательщик","покупатель",.perform (.pay 55)⟩

private theorem acquired : amount (file 11) = 5500 := rfl

theorem combined (expired : Prop) :
    ∃ o, Composition.Witness ThirdPartyClaims.model (assessment (some 9) expired) o ∧
      o.money.received.credited = 7500 ∧ o.money.third.sellerPrincipal = 6500 ∧
      o.money.third.acquiredPrincipal = 5500 ∧ o.money.accounts (.debt .second) = 12000 ∧
      (o.defence demand ↔ ¬expired) ∧ checkedFlag (assessment (some 9) expired).history o = some true := by
  let a := assessment (some 9) expired
  obtain ⟨o,w⟩ := ThirdPartyClaims.jointly_realizable a ⟨⟨rfl,rfl,rfl⟩,by change 9 ≤ 11; decide⟩
  obtain ⟨⟨l,_,amt,_,answer⟩,parts⟩ := (Family.witness_iff ..).mp w
  have other := (parts (.paid .recipient) trivial).1.2.2.2.2.1
  have seller := l.2.2.1.trans (congrArg PaymentComponents.Debt.principal l.2.1)
  have second := l.2.2.2.2.1.trans (congrArg PaymentComponents.Debt.total other)
  refine ⟨o,w,l.1,seller.trans (show (posted (file 11)).remaining.principal = 6500 by decide),
    amt.trans acquired,second.trans (show (otherOpening (file 11)).total = 12000 by decide),?_,?_⟩
  · rw [answer,amt,show amount a.history.toFile = 5500 from acquired]
    change (5500 ≠ 0 ∧ "плательщик" = "плательщик" ∧ "покупатель" = "покупатель" ∧
      demand.requested = demand.requested ∧ True ∧ ¬(expired ∧ True)) ↔ ¬expired
    simp
  · apply (flag_exact a o w).1.mpr
    left
    refine ⟨rfl,fun _ => ⟨9,.inl rfl⟩,?_⟩
    rintro _ n (h|⟨_,h⟩)
    · have eq : 9 = n := Option.some.inj h
      subst n
      exact Nat.le_refl _
    · contradiction

theorem missing :
    ∃ o, Composition.Witness ThirdPartyClaims.model (assessment none False) o ∧
      checkedFlag (assessment none False).history o = none ∧ o.money.third.acquiredPrincipal = 5500 := by
  obtain ⟨o,w⟩ := ThirdPartyClaims.jointly_realizable (assessment none False) ⟨⟨rfl,rfl,rfl⟩,by decide⟩
  refine ⟨o,w,(flag_exact _ _ w).2.mpr ⟨?_,?_⟩,((Family.witness_iff ..).mp w).1.2.2.1⟩
  · intro h
    obtain ⟨n,b|b⟩ := h () <;> contradiction
  · rintro _ _ (h|⟨_,h⟩) <;> contradiction

theorem mismatch :
    ¬∃ o, Composition.Witness ThirdPartyClaims.model (assessment (some 8) False) o ∧
      checkedFlag (assessment (some 8) False).history o = some true := by
  rw [confirmed_iff (assessment (some 8) False) ⟨⟨rfl,rfl,rfl⟩,by decide⟩]
  rintro (⟨_,_,proper⟩|⟨h,_⟩)
  · exact (by decide : ¬9 ≤ 8) (proper () 8 (.inl rfl))
  · contradiction

end Obligations.Audit.ThirdPartyBookTests
