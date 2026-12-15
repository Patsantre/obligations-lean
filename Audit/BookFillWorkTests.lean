import Audit.BookFillWorkScope
import Audit.BookCashCollectionTests
namespace Obligations.Audit.BookFill.ChargeTests
open BookReadings
open BookCashElectionTests (file hearing award)
open BookCashWorkTests (incident issuer proof confirmed)
open BookCashClaimantsTests (refund collect)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- Отдельная реконструкция с допущением понуждения к ремонту. -/
def hypotheticalRepair : WorkCase String :=
  ⟨BookCashElectionTests.file,"другая",hearing,award,14,incident .delegated,BookCashRemediesTests.quote,
    23,.expense,BookCashCollectionTests.flow 4,4,true,issuer,proof⟩

/-- Основной пример по с. 33. Исполнение работы в натуре не присуждается. -/
def repair : WorkCase String :=
  ⟨BookCashElectionTests.file,"другая",
    {hearing with excludes := fun s => hearing.excludes s ∨ s = .natureOfDuty},
    .noInKindOrder,14,incident .delegated,BookCashRemediesTests.quote,
    23,.expense,BookCashCollectionTests.flow 4,4,true,issuer,proof⟩

theorem hypotheticalRepairOK : WorkOK hypotheticalRepair :=
  ⟨by decide,BookCashRemediesTests.intervals true,rfl,rfl,BookCashWorkTests.confirmed,BookCashCollectionTests.ok⟩

theorem repairOK : WorkOK repair :=
  ⟨by decide,BookCashRemediesTests.intervals true,rfl,rfl,BookCashWorkTests.confirmed,BookCashCollectionTests.ok⟩

theorem alternative_only :
    repair.file.buyer = secondBill.buyer ∧ repair.file.seller = secondBill.seller ∧
    BookLodging.post claimPool refund = some repair.file.amount ∧
    BookLodging.post claimPool collect ≠ some repair.file.amount :=
  ⟨rfl,rfl,refund_blocks.2.1,by rw [refund_blocks.1]; decide⟩

theorem amounts (y : Block.values (workBlock String))
    (ok : Block.solved ⟨none,.prohibited⟩ sarbash (workBlock String) (workSource repair) y) :
    y .court = (0 : Nat) ∧ (y .expense).additionalCost = 11 ∧
    (y .extra).1.primary = 5 ∧ (y .extra).1.againstAdditional = 4 ∧
    (y .priority).claims.total = 13 := by
  obtain ⟨_,_,_,court,_,_,_,_,cost,sum,extra,total⟩ := work_read repair _ _ y repairOK ok
  change (y .extra).1.primary + 6 = 11 at sum
  change (y .priority).claims.total + 6 = 8 + 11 at total
  have left : (y .extra).1.primary = 5 := by omega
  rw [left] at extra
  exact ⟨court,cost,left,extra,by omega⟩
end Obligations.Audit.BookFill.ChargeTests
