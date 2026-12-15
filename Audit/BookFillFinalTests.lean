import Audit.BookFillFinalRead
namespace Obligations.Audit.BookFill.ChargeTests
open BookReadings
open BookCashExitTests (consent)
open PersonalLiquidationConsistency (Sequence)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable (part objected intact yes : Bool) (seq : Sequence)
def finish : Finale String :=
  ⟨BookCashExitTests.account,"старший","дополнительный",consent yes,part,objected,intact,seq,
    BookCashOffsetTests.expired.other,BookCashOffsetTests.expired.notice,BookCashRaceTests.t,
    BookCashOffsetTests.barred⟩

local notation "F" => finish part objected intact yes seq
theorem heldThree : BookExit.holding BookCashExitTests.account "дополнительный" "старший" 3 "дополнительный" := ⟨_,rfl,rfl,rfl,rfl⟩

theorem expiry : BookCashOffsetTests.expired.notice.active.limitationExpired.atTime BookCashRaceTests.t = some true := rfl
theorem vote_result : (BookExit.deed BookCashExitTests.account "дополнительный" (consent yes)).continues
    (BookExit.instrument BookCashExitTests.account "дополнительный") (BookExit.t BookCashExitTests.account 6) =
      .ok yes := by cases yes <;> rfl

theorem finish_ok : FinalOK F sarbash := by
  have risk := (BookExit.risk_exact _).mp BookCashScopeTests.riskResult
  have indexed := (BookExit.support_exact _ seq).mp (BookCashScopeTests.indexedSupport seq)
  exact ⟨BookCashScopeTests.priority,expiry,heldThree,(by decide : "дополнительный" ≠ "Д"),
    BookCashExitTests.accord .sarbash part,BookCashExitTests.release objected intact,
    ⟨_,BookCashExitTests.replace yes⟩,⟨yes,vote_result yes⟩,indexed.1,indexed.2.1,indexed.2.2,
    risk.1,risk.2.1,risk.2.2⟩

theorem contrasting_offset :
    BookCashOffsetTests.primary.applied = 0 ∧ BookCashOffsetTests.later.applied = 150 ∧
    BookCashOffsetTests.primary.holderRemaining = 700 ∧ BookCashOffsetTests.later.holderRemaining = 550 ∧
    BookCashOffsetTests.barred.applied = 0 := ⟨rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookFill.ChargeTests
