import Audit.BookCashSolver
import Audit.BookCashOffsetTests

namespace Obligations.Audit.BookCashSolverTests
open BookCash BookCashTests BookCashRaceTests BookCashEstateTests
open BookCashSaleTests (sale)
open BookCashContractTests (j ready)
open BookCashOffsetTests (request expired primary later barred joint collision)

/-- Образец для запуска. Судебное решение, суммы и результаты уступки не вводятся. -/
def compute (mode : AssignedSetoff.Reading) (m : Offset String) (heir : Estate String String) :=
  solve d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt u m mode heir

def summary (mode : AssignedSetoff.Reading) (m : Offset String) (heir : Estate String String) :=
  (compute mode m heir).map fun y =>
    let account := estateBalance d cash a (reg 300) sale (afterOffset y.totals y.posting)
      u y.state heir
    (y.totals.due,y.posting.applied,y.state.account.remaining,
     account.toOption.map fun ans => (ans.afterPayments,ans.recoverable))

theorem stored (m : Offset String) (mode : AssignedSetoff.Reading)
    (o : AssignedSetoff.Result String) (ex : joint m mode o) :
    ∃ y, compute mode m h = some y ∧ y.posting = o ∧ y.totals = totals 300 ∧
      ∀ n, integrated d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt u n m mode h y j refusalCase ↔
        BookSanctions.allowed (BookRevaluation.docket d days) n := by
  obtain ⟨state,decision,second,w⟩ := ex
  let y : Proposal String := ⟨true,.protectedThirdParty,report,totals 300,o,state,decision⟩
  have found := (solve_exact d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt u m mode h y j refusalCase admitted separate ready).mpr
    ⟨some 16,w,second,foreign_all d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt (totals 300) u (some 16)
      true .protectedThirdParty report m mode o state decision h w⟩
  refine ⟨y,found,rfl,rfl,fun n => ?_⟩
  rw [solve_all d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt u n m mode h y j refusalCase admitted separate ready found y]
  simp

theorem replay_rejected (mode : AssignedSetoff.Reading) :
    compute mode request collision = none := by
  apply (solve_none d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt u request mode collision j refusalCase admitted separate ready).mpr
  rintro ⟨y,n,w,_⟩
  have no : ¬ closedDates d cash (reg 300) sale (contest 300) u request collision := by decide
  exact no w.2.2.2.2.2.2.1

theorem examples :
    (∃ y, compute .sarbash2016 request h = some y ∧ y.posting = primary) ∧
    (∃ y, compute .plenum54 request h = some y ∧ y.posting = BookCashOffsetTests.later) ∧
    (∃ y, compute .sarbash2016 expired h = some y ∧ y.posting = barred) := by
  obtain ⟨x,one,a1,_⟩ := stored _ _ _ BookCashOffsetTests.primary_case
  obtain ⟨y,two,a2,_⟩ := stored _ _ _ BookCashOffsetTests.later_case
  obtain ⟨z,three,a3,_⟩ := stored _ _ _ BookCashOffsetTests.barred_case
  exact ⟨⟨x,one,a1⟩,⟨y,two,a2⟩,⟨z,three,a3⟩⟩

end Obligations.Audit.BookCashSolverTests
