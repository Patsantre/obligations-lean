import Audit.BookFillPriority
namespace Obligations.Audit.BookFill.ChargeTests
open Surety ClaimTransfer Priority

def contestIV (g : DealFacts String String) :=
  portionRace limited splitSale provedIV 5 endDate g "платёж Ф" 450 400

def ruling (n : Nat) : DebtorFinding String String :=
  ⟨"поставка","платёж Ф","уступка","повторная уступка","Ф",.established n,endDate⟩

def dueIV (facts : List (DebtorFinding String String)) :=
  ((contestIV caseIV).positionAt endDate endDate facts).map fun pos =>
    pos.map fun a => (a.assigned,a.discharged,a.actuallyReceived)

def tiedIV := {caseIV with third := {caseIV.third with acquired := provedIV.effective}}

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem orderedIV :
    (contestIV caseIV).atTime caseIV.paidOn endDate =
      .ok ⟨some ⟨"уступка","Ц",⟨5,1⟩,600⟩,[⟨"повторная уступка","Ф",⟨5,4⟩,0⟩]⟩ := by rfl

theorem tieIV : (contestIV tiedIV).atTime caseIV.paidOn endDate = .error .sameMoment := by rfl

theorem chargedIV : (contestIV caseIV).riskAt "платёж Ф" caseIV.knowledge endDate endDate endDate =
    observed caseIV .risk := by rfl

theorem creditedIV : dueIV [ruling 150] = .ok (some (350,250,0)) := by rfl


theorem reverseIV :
    (let x := contestIV caseIV
     {x with offers := x.offers.reverse}.atTime caseIV.paidOn endDate) =
       (contestIV caseIV).atTime caseIV.paidOn endDate := by rfl

theorem uncertainIV :
    dueIV [] = .error .debtorEvidence ∧
    dueIV [ruling 0,ruling 150] = .error .debtorEvidence ∧
    dueIV [ruling 151] = .error .debtorEvidence ∧
    dueIV [ruling 0] = .ok (some (500,100,0)) ∧
    dueIV [ruling 75] = .ok (some (425,175,0)) :=
  ⟨by rfl,by rfl,by rfl,by rfl,by rfl⟩

def reconciledIV (report : Report32) (n credit left discharged cash : Nat) :=
  complete32 caseIV report n ∧
  (contestIV caseIV).riskAt "платёж Ф" caseIV.knowledge endDate endDate endDate = report .risk ∧
  dueIV [ruling credit] = .ok (some (left,discharged,cash))

theorem reconciled_exact (report : Report32) (n credit left discharged cash : Nat)
    (branch : credit = 0 ∨ credit = 75 ∨ credit = 150) :
    reconciledIV report n credit left discharged cash ↔
      n = 0 ∧ report = observed caseIV ∧ left + credit = paidIV.holderBalance ∧
      discharged = paidIV.discharged + credit ∧ cash = 0 := by
  unfold reconciledIV
  rw [complete32_exact _ basicIV matching.1,chargedIV,partial_account.1,partial_account.2.2.1]
  constructor
  · rintro ⟨⟨rfl,rfl⟩,_,h⟩
    refine ⟨rfl,rfl,?_⟩
    rcases branch with rfl|rfl|rfl
    · rw [uncertainIV.2.2.2.1] at h
      cases h
      exact ⟨rfl,rfl,rfl⟩
    · rw [uncertainIV.2.2.2.2] at h
      cases h
      exact ⟨rfl,rfl,rfl⟩
    · rw [creditedIV] at h
      cases h
      exact ⟨rfl,rfl,rfl⟩
  rintro ⟨rfl,rfl,h,rfl,rfl⟩
  refine ⟨⟨rfl,rfl⟩,rfl,?_⟩
  rcases branch with rfl|rfl|rfl
  · rw [show left = 500 by omega]
    exact uncertainIV.2.2.2.1
  · rw [show left = 425 by omega]
    exact uncertainIV.2.2.2.2
  · rw [show left = 350 by omega]
    exact creditedIV

end Obligations.Audit.BookFill.ChargeTests
