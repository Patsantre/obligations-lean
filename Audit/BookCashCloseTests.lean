import Audit.BookCashCloseExact
import Audit.BookCashClosingTests

namespace Obligations.Audit.BookCashCloseTests
open BookCash BookCashTests BookCashRaceTests BookCashEstateTests BookCashBondTests
open BookCashClosingTests (base closing first finalAccount)
open BookCashSaleTests (sale)
open BookCashContractTests (j ready)
open BookCashOffsetTests (request)

def sample : ClosingResult String :=
  ((first,.incoming,350),(original,.incoming,350),(paid,.incoming,290),finalAccount)

def compute (mode : AssignedSetoff.Reading) (k : Bond String) (f : Closing) :=
  runClosing d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request mode h k f

theorem jointly : reconciledBond d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing sample :=
  ⟨rfl,rfl,⟨rfl,by decide,by decide,rfl,rfl,rfl⟩,
    ⟨rfl,rfl,by decide,rfl,rfl,rfl,rfl,by decide,Or.inl rfl⟩,BookCashClosingTests.combined⟩

theorem computed : compute .sarbash2016 capped closing = some sample :=
  (reconcile_exact d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing
    admitted separate ready sample).mpr jointly

def summary (mode : AssignedSetoff.Reading) (k : Bond String) (f : Closing) :=
  (compute mode k f).map fun t =>
    let (one,two,three,account) := t
    let part := Surety.splitPayment f.sent one.2.2 two.2.2
    (one.2.2,two.2.2,three.2.2,part.creditedFromSurety,part.excess,part.repeated,
      account.afterPayments,account.recoverable)

end Obligations.Audit.BookCashCloseTests
