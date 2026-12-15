import Audit.BookThirdRegisterCross
namespace Obligations.Audit.BookThirdRegister
open BookChoiceGroups ThirdPartyPayment
open PersonalLiquidationConsistency (Sequence)
open BookRemedyRegister (exampleFile)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option quotPrecheck false

def neighbour : Proposal := ⟨false,.absent,.absent,false,true,true⟩
def sample (p : Proposal) (b : SarbashBasis) (barred returned direct : Bool) : Version where
  proposal := p
  basis := b
  setoff := ⟨900,2,.received 4,barred⟩
  deposit := ⟨⟨3,900⟩,by change 900 ≤ 3000; decide,.uncertainCreditor,
    if returned then .lawfullyReturned 6 (by decide) else .held⟩
  delivery := ⟨"исполнитель",by change "исполнитель" ≠ "К"; decide,
    by change "исполнитель" ≠ "Д"; decide,.creditorKnewOrShouldKnow,direct,2,4,true,true⟩

def trial (v : Version) : Case := (BookReceiveRegister.sample BookReceiveRegister.former,v)
def one := trial (sample neighbour .independentUncompensatedInterest false true false)
def alt (barred returned direct : Bool) :=
  trial (sample neighbour .independentUncompensatedInterest barred returned direct)

variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Sheet" => fun i j => shared part objected intact yes seq 15 (exampleFile 6)
  none Bill single [] [] i j true (12,15) none

theorem examples105 :
    (Sheet) one [] ∧ ¬ (Sheet) one [alt true true false] ∧
    ¬ (Sheet) one [alt false false false] ∧ ¬ (Sheet) one [alt false true true] ∧
    ¬ (Sheet) (trial (sample neighbour .agreedGift false true false)) [] ∧
    ¬ (Sheet) (trial (sample neighbour .dischargesOwnDebt false true false)) [] ∧
    (events one.2 3).2.2.2 = some ⟨3,900⟩ ∧ (events one.2 6).2.2.2 = none ∧
    (events one.2 3).2.1 = none ∧ (events one.2 4).2.1 = some ⟨2,900⟩ ∧
    (parties one.2).concurrent = false ∧ (parties (alt false true true).2).concurrent = true := by
  simp only [← decision105]
  decide

theorem boundary105 :
    let r := chain one.1.2 one.2.basis 3
    (Sheet) one [] ∧ (∀ f, recover r.1 f ≠ recover r.2 f ↔ 1500 < f) ∧
    recover r.1 1800 = ⟨1800,0,0⟩ ∧ recover r.2 1800 = ⟨1500,300,0⟩ := by
  have ok := (examples105 part objected intact yes seq).1
  refine ⟨ok,?_,rfl,rfl⟩
  intro f
  exact (priority105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] []
    one [] true (12,15) none ok one (by simp) 3 f).trans (and_iff_right rfl)

end Obligations.Audit.BookThirdRegister
