import Audit.BookVersionsRebuild
namespace Obligations.Audit.BookFill.Versions.Tests
open Consistency Composition BookReadings BookChronology Identity Documents
open ChargeTests BookSanctionTests Origin
set_option maxHeartbeats 100000
set_option maxRecDepth 8192


variable (n : Pending) (first last : Observed)

def sixteen : Pending := ⟨16,by decide⟩

theorem matching :
    courtRef (records n first last false) = courtRef (records n first last true) := by
  let ds := records n first last
  have court : courtRef (ds false) = courtRef (ds true) := by
    refine Prod.ext rfl ?_
    change query (ds false).book [] relief = query (ds true).book [] relief
    dsimp only [ds,records,scenarios,branch,Events.prepare,Origin.build]
    rw [Documents.court_input,Documents.court_input]
    rfl
    · exact laterSale
    · exact ⟨minor.valid,minor.afterInterest,minor.booked,minor.ended,minor.start,minor.atReceipt,minor.split,minor.dueNow⟩
  exact court

open BookCashBankTests (L over rates award2 check2)
theorem alternative : Preserved (records n first last false)
    (records sixteen first last false) := by
  refine ⟨Eq.refl (ctx pending),?_,Eq.refl (⟨L over,"кандидат",rates,award2,check2,50,none,by decide,by intro _ h; contradiction⟩ : BankSource String),Eq.refl (some first.val),Eq.refl limited,
    Eq.refl (receive cappedOut 5 partialSale),Eq.refl 100,Eq.refl endDate,Eq.refl 8,
    Eq.refl 500,Eq.refl (⟨none,.prohibited⟩ : Terms)⟩
  exact (matching sixteen first last).trans (matching n first last).symm

theorem provisional (fixed : Bool → Prop) :
    (∃ next, settlement (records n first last) fixed next) ↔
      (fixed false → n.val = 16) ∧ first.val = last.val := by
  let ds := records n first last
  constructor
  · rintro ⟨next,h⟩
    have bank : question ds false = question ds true := by
      refine Prod.ext rfl ?_
      exact (ds false).describes.source.trans (ds true).describes.source.symm
    have part := (necessary ds fixed h).2 false true first.val last.val bank rfl rfl
    change first.val + (BookCashBankTests.award2.grossLiability : Int) =
      last.val + (BookCashBankTests.award2.grossLiability : Int) at part
    refine ⟨?_,by omega⟩
    intro lock
    have same : next = ds := by
      funext i
      cases i
      · exact h.2.1 false lock
      exact respect_filed ds fixed h true (by intro bad; cases bad)
    have joint := h.2.2.2
    rw [same] at joint
    exact ((mixed n first last).mp joint).1
  rintro ⟨hold,bank⟩
  by_cases eq : n.val = 16
  · exact ⟨ds,fun _ => unchanged_frame _,fun _ _ => rfl,fun _ _ => rfl,
      (mixed n first last).mpr ⟨eq,bank⟩⟩
  refine ⟨records sixteen first last,?_,?_,?_,(mixed sixteen first last).mpr ⟨rfl,bank⟩⟩
  · intro i
    cases i
    · exact alternative n first last
    exact unchanged_frame _
  · intro i
    cases i
    · exact fun f => (eq (hold f)).elim
    exact fun _ => rfl
  intro i
  cases i
  · intro p
    exact (eq (Option.some.inj p.symm)).elim
  exact fun _ => rfl

end Obligations.Audit.BookFill.Versions.Tests

