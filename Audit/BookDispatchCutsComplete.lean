import Audit.BookDispatchCutsShared
namespace Obligations.Audit.BookDispatchCuts
open IndependentGuarantee IndependentGuarantee.Variation IndependentGuarantee.Commencement
open BookPairCuts BookAutonomyCuts BookDispatch
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "At" => BookDispatchCuts.shared part objected intact yes seq

theorem examples105 :
    At .send .one .early .ready ∧ At .send .two .intervening .ready ∧
    At .hand .three .intervening .ready ∧ At .send .four .outOfOrder .badOrder ∧
    At .send .five .silent .badOrder ∧ At .waitReceipt .one .silent .notOpen ∧
    At .draft .one .silent .badOrder := by
  simp only [← BookDispatchCuts.decision105]
  decide

theorem boundary105 :
    collect (casesAt .send 2) 3 4 = paymentTo 3 ∧
    (∀ u f, At .send .five u f → Pattern.silent = u ∧ Finding.badOrder = f) ∧
    inspect (casesAt .send 5) = inspect (casesAt .waitReceipt 1) ∧
    (casesAt .send 5).stateAt ⟨15,3⟩ = .error .chronology ∧
    ¬ timely ⟨14,none⟩ ∧ strict ⟨14,none⟩ (.exact stepTime) = .error .orderUnknown := by
  obtain ⟨_,b,_,_,d,e,_⟩ := BookDispatchCuts.examples105 part objected intact yes seq
  refine ⟨(timing105 part objected intact yes seq _ _ _ b).2,
    BookDispatchCuts.unique105 part objected intact yes seq _ _ _ _ d,
    d.2.1.trans e.2.1.symm, hidden.2,?_,rfl⟩
  intro h
  have t := h 4
  exact (by decide : ¬ BookDispatch.le (orderAt ⟨14,none⟩ 4) stepTime) t

end Obligations.Audit.BookDispatchCuts
