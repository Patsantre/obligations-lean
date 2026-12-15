import Audit.BookCashContractJoint
import Audit.BookCashEstateTests

namespace Obligations.Audit.BookCashContractTests
open BookCash BookCashTests BookCashRaceTests BookCashEstateTests
open BookCashSaleTests (sale)

def j : Attempt String String := ⟨"весь договор","кандидат","возврат",30⟩
def f := inventory d days j

theorem ready : attemptReady d days j := ⟨by decide,by decide,by decide,by decide,rfl,rfl⟩

theorem together :
    secondPosition d days j refusalCase ∧
    succession d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt
      (totals 300) u (some 16) true .protectedThirdParty report b v h answer := by
  apply (complete_case d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt
    (totals 300) u (some 16) true .protectedThirdParty report b v h j refusalCase
    admitted separate ready answer).mp
  rfl

def status := (f.assess d.horizon.cut d.horizon.known).toOption
def disposition := status.bind fun decision =>
  (f.creditFile (credit d j) decision.disposition d.horizon.cut d.horizon.known
    (decision.voidFor j.credit)).toOption.join
def outcome := disposition.bind fun doc =>
  (doc.proposal.atTime doc.claim doc.terms d.horizon.cut).toOption

example : status.map (fun q => q.status) = some .invalid ∧
    status.map (fun q => (f.debtAt q (duty d days) d.horizon.cut).mode) = some .originalOnly ∧
    outcome = some (.annulled .invalidContractTransfer) ∧
    (duty d days).source.claim.quantity = 100 := ⟨rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookCashContractTests
