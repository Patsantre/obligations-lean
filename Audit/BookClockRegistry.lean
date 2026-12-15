import Audit.BookClockMinutes
import Audit.BookPayerTests
namespace Obligations.Audit.BookClock
open Consistency Composition

open PerformanceTerm PaymentAllocation BookFill BookFill.ChargeTests
open BookPaymentLiabilityTests (c)
open BookSuretyPayment DatedPaymentConsistency

def aligned (p : BookPayments.Contract) (x y : Window) :=
  p.calendar.validDaysAfterDate p.first.date p.first.count x ∧
  p.calendar.validDaysAfterDate p.second.date p.second.count y

def changes (cal : Calendar) : BookPayments.Contract := {c with calendar := cal}

theorem open_exact (cal : Calendar) (n : Nat) :
    cal.lastDay n = n ↔ n ∉ cal.closedDays := by
  obtain ⟨le,ok,early⟩ := cal.firstOpenAtOrAfter n
  exact ⟨fun h => h ▸ ok,fun h => Nat.le_antisymm
    (Nat.le_of_not_gt (fun lt => h (early _ (Nat.le_refl _) lt))) le⟩

theorem aligned_exact (cal : Calendar) :
    (∃ x y, aligned c x y ∧ aligned (changes cal) x y) ↔
      1 ∉ cal.closedDays ∧ 4 ∉ cal.closedDays := by
  constructor
  · rintro ⟨x,y,⟨a,b⟩,⟨e,f⟩⟩
    have one : x = ⟨1,1,by decide⟩ :=
      daysAfterDate_compatible _ _ _ _ _ a ⟨rfl,by decide,by decide,by intro i l u; exact False.elim (Nat.not_lt_of_le l u)⟩
    have two : y = ⟨1,4,by decide⟩ :=
      daysAfterDate_compatible _ _ _ _ _ b ⟨rfl,by decide,by decide,by intro i l u; exact False.elim (Nat.not_lt_of_le l u)⟩
    subst x y
    exact ⟨e.2.2.1,f.2.2.1⟩
  rintro ⟨a,b⟩
  refine ⟨⟨1,1,by decide⟩,⟨1,4,by decide⟩,
    ⟨⟨rfl,by decide,by decide,?_⟩,⟨rfl,by decide,by decide,?_⟩⟩,
    ⟨rfl,Nat.le_refl _,a,?_⟩,⟨rfl,Nat.le_refl _,b,?_⟩⟩
  all_goals intro i l u; exact False.elim (Nat.not_lt_of_le l u)

variable {Key Party : Type} (p : Surety.ConsecutivePayments Key Party) (b other : Nat)

theorem direction_fixed (a k : BookPayments.Contract) (x : Amounts) :
    Witness datedPayment (BookPayments.dated (file p b other a)) x ↔
    Witness datedPayment (BookPayments.dated (file p b other k)) x := by
  rw [dates,dates]

def paired (cal : Calendar) :=
  ∃ x y z, aligned c x y ∧ aligned (changes cal) x y ∧
    Witness datedPayment (BookPayments.dated (file limited 1500 100 c)) z ∧
    Witness datedPayment (BookPayments.dated (file limited 1500 100 (changes cal))) z ∧
    z.first = 1000 ∧ z.second = 0

theorem paired_exact (cal : Calendar) :
    paired cal ↔ 1 ∉ cal.closedDays ∧ 4 ∉ cal.closedDays := by
  rw [← aligned_exact]
  constructor
  · rintro ⟨x,y,_,a,k,_⟩
    exact ⟨x,y,a,k⟩
  rintro ⟨x,y,a,k⟩
  exact ⟨x,y,shares (BookChronology.pair limited 0 1500),a,k,(dates ..).mpr rfl,(dates ..).mpr rfl,rfl,rfl⟩

end Obligations.Audit.BookClock
