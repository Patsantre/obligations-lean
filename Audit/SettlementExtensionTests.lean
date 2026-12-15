import Audit.SettlementRejected
import Audit.SettlementSearchTests

namespace Obligations.Audit.SettlementExtensionTests
open SettlementPaths SettlementExtension SettlementSearchTests
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def flexible := guarantor ⟨100,0,0,some 60,.unresolved,10⟩
def determined := guarantor ⟨100,0,0,some 60,.absenceOfIntentProved,10⟩
def review (b : Basis) (n : Nat) :=
  (totals b date,rejected b n date)

theorem choices :
    review flexible 50 = ([some 50,some 90],[some 90]) ∧
    review flexible 90 = ([some 50,some 90],[some 50]) ∧
    review flexible 70 = ([some 50,some 90],[some 50,some 90]) ∧
    rejected determined 50 date = [] := by decide

theorem distinct :
    rejected (fine (penalty 1 0) .bookGap) 0 date = [none] ∧
    rejected (fine (penalty 1 0) .keepMinimum) 1 date = [] ∧
    rejected (filing ⟨9,4,6,1⟩) 7 date = [some 4,some 5,some 6] ∧
    rejected (bankLoss ⟨⟨4,2,1⟩,5,none⟩) 4 date = [some 2,some 3,some 3] ∧
    rejected (bankLoss ⟨⟨4,2,1⟩,5,some ⟨4,1,0⟩⟩) 4 date = [] := by decide

theorem strict (cash : Nat) :
    run flexible 50 cash date (by decide) = true ∧
    ¬ stable flexible 50 cash date ∧ stable determined 50 cash date := by
  have v : Valid flexible date := ⟨by decide,trivial⟩
  have d : Valid determined date := ⟨by decide,trivial⟩
  refine ⟨(SettlementExtension.any _ _ _ _ v).mp (by decide),?_,?_⟩
  · rw [← scan_iff _ _ _ _ v,← fast _ _ _ _ v]
    decide
  rw [← scan_iff _ _ _ _ d,← fast _ _ _ _ d]
  decide

end Obligations.Audit.SettlementExtensionTests
