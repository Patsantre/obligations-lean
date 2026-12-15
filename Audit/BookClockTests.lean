import Audit.BookClockTable
namespace Obligations.Audit.BookClock
open Consistency Composition

open PerformanceTerm ReciprocalPerformance

def sale : Exchange String Nat := ⟨"магазин","покупатель",2,5,by decide,by decide,id,id⟩
def receipts : Journal := [⟨.customer,8,7⟩,⟨.customer,3,6⟩,⟨.provider,4,1⟩,
  ⟨.customer,6,2⟩,⟨.customer,6,2⟩]

theorem advance :
    fullDay sale receipts .customer 5 = none ∧
    fullDay sale receipts .customer 6 = some 6 ∧
    fullDay sale receipts .customer 9 = some 6 ∧
    due sale receipts .provider 9 ⟨[13,14]⟩ generalDemand = .ok (.determined ⟨7,15,by decide⟩) ∧
    protection sale (deal .provider {} generalDemand 4) receipts .provider .refuse none 5 =
      .ok ⟨1,.unnecessary⟩ ∧
    protection sale (deal .provider {} generalDemand 4) receipts .provider .refuse none 6 =
      .ok ⟨0,.unnecessary⟩ := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem overlap :
    let t := Trigger.mk (some 3) (some ⟨10,some 4⟩)
    let w := Term.afterEvent t (.calendarDays 2 (by decide))
    w.schedule ⟨[5]⟩ 9 = .determined ⟨4,6,by decide⟩ ∧
    w.schedule ⟨[5]⟩ 10 = .determined ⟨5,6,by decide⟩ := ⟨rfl,rfl⟩

theorem hidden_change :
    ¬ paired ⟨[4]⟩ ∧
    ∃ z, Witness DatedPaymentConsistency.datedPayment
        (BookPayments.dated (BookFill.file BookFill.ChargeTests.limited 1500 100 BookPaymentLiabilityTests.c)) z ∧
      Witness DatedPaymentConsistency.datedPayment
        (BookPayments.dated (BookFill.file BookFill.ChargeTests.limited 1500 100 (changes ⟨[4]⟩))) z := by
  obtain ⟨_,_,z,_,_,w,_⟩ := (paired_exact {}).mpr (by decide)
  exact ⟨by rw [paired_exact]; decide,z,w,(direction_fixed ..).mp w⟩

theorem precision :
    overdue ⟨1,5,by decide⟩ 3 = none ∧ overdue ⟨1,5,by decide⟩ 30 = some true ∧
    overdue ⟨1,5,by decide⟩ 1 = some false := by decide

end Obligations.Audit.BookClock
