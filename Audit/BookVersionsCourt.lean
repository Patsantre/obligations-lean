import Audit.BookVersionsInput
namespace Obligations.Audit.BookFill.Versions.Tests
open Consistency Composition BookReadings BookChronology Identity Documents
open ChargeTests BookSanctionTests Origin
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

abbrev Pending := {n : Nat // 12 ≤ n ∧ n ≤ 39}
variable (n : Pending) (first last : Observed)

def pending_ok : BookSanctions.allowed (ctx pending) (some n.val) :=
  (BookSanctions.unfiled _ BookSanctionTests.before rfl _).mpr n.property

noncomputable def records : Bool → Source String sarbash
  | false => (scenarios pending first (.inl rfl) BookSanctionTests.before false).compile
      (some n.val) (pending_ok n)
  | true => (scenarios policy last (.inr (.inr rfl)) BookSanctionTests.checked true).compile
      (some 16) ((BookSanctions.filed _ BookSanctionTests.checked
        (doc := doc 16) rfl (n := 16) rfl _).mpr rfl)

theorem mixed :
    JointlyRealizable (combined (records n first last)) ↔ n.val = 16 ∧ first.val = last.val := by
  let ds := records n first last
  have bank : question ds false = question ds true := by
    refine Prod.ext rfl ?_
    exact (ds false).describes.source.trans (ds true).describes.source.symm
  have court : courtRef (ds false) = courtRef (ds true) := by
    refine Prod.ext rfl ?_
    change query (ds false).book [] relief = query (ds true).book [] relief
    dsimp only [ds,records,scenarios,branch,Events.prepare,Origin.build]
    rw [Documents.court_input,Documents.court_input]
    rfl
    · exact laterSale
    · exact ⟨minor.valid,minor.afterInterest,minor.booked,minor.ended,minor.start,minor.atReceipt,minor.split,minor.dueNow⟩
  have main := pair (records n first last) first.val last.val rfl rfl court bank
  change _ ↔ some n.val = some 16 ∧
    first.val + (BookCashBankTests.award2.grossLiability : Int) =
    last.val + (BookCashBankTests.award2.grossLiability : Int) at main
  rw [main,Option.some.injEq]
  omega

theorem changes :
    (records n first last false).book.day = 8 ∧
    (records n first last true).book.day = 9 ∧
    (records n first last false).book.amount = 500 ∧
    (records n first last true).book.amount = 300 ∧
    (records n first last false).court.terms.record = none ∧
    (records n first last true).court.terms.record = some (doc 16) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookFill.Versions.Tests
