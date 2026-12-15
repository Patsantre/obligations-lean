import Audit.CreditMoneyCalendar
import Audit.CreditMoneyScanTests

namespace Obligations.Audit.CreditMoneyCalendarTests
open CreditMoneyCalendar CreditMoneyScanTests CreditMoneyLinkedTests CreditMoneyVerdict
open BatchCounterExample (dir i1 i2 rent)
open BatchCounterLater (vs accepted)
open BatchCounterCreditMix (f final connected actual trace)
open BatchSettlementTests (input)

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

noncomputable def asOf := day f dir [i1,i2] vs final connected .asOf
noncomputable def full := day f dir [i1,i2] vs final connected .full

theorem computed : asOf 8 = morning ∧ asOf 9 = noon ∧ asOf 10 = endDay := by
  refine ⟨snapshot_eq _ _ _ _ _ _ 8 morning rfl rfl snap,?_,?_⟩
  · exact snapshot_eq _ _ _ _ _ _ 9 noon rfl rfl actual
  exact snapshot_eq _ _ _ _ _ _ 10 endDay rfl rfl actual

theorem both (s : CreditMoneyRegistry.Reading) :
    CreditMoneyAllKeys.common f dir input [i1,i2] vs s (asOf 8) ([9,10].map asOf) := by
  have linked := CreditMoneyLinked.assemble f dir input _ _ _ trace accepted actual
  apply (calendar f dir _ _ _ input connected linked .asOf s 8 [9,10]).mp
  change validate s (asOf 8) [asOf 9,asOf 10] = none
  rw [computed.1,computed.2.1,computed.2.2]
  cases s
  · exact allPass.1
  exact allPass.2

theorem flagged (s : CreditMoneyRegistry.Reading) :
    validate s (full 8) [full 9] =
      some (.incomplete ⟨⟨8,0⟩,rent.target,.failure (.factNeeded "зачёт/2/2з/0")⟩) := by
  unfold validate
  split
  · rename_i e h
    have eq := Option.some.inj (h.symm.trans hidden.2)
    rw [eq]
  rename_i h
  cases h.symm.trans hidden.2

theorem noSilentDrop (s : CreditMoneyRegistry.Reading) :
    ¬ CreditMoneyAllKeys.common f dir input [i1,i2] vs s (full 8) ([9].map full) := by
  have linked := CreditMoneyLinked.assemble f dir input _ _ _ trace accepted actual
  intro w
  have h := (calendar f dir _ _ _ input connected linked .full s 8 [9]).mpr w
  change validate s (full 8) [full 9] = none at h
  rw [flagged] at h
  contradiction

end Obligations.Audit.CreditMoneyCalendarTests
