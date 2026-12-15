import Audit.SharedRateCalendar
import Audit.BookOrderFormCommonUnionCalendarCompare
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace FromForm
variable {B : Type} [DecidableEq B] (z : Intake.Packet P B)
  (rows : List (Notice String)) (o : Order) (s : Summary String P)
open BookSuretyPayment
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
namespace Common
open Timeline Timeline.Slices Timeline.Slices.Vouchers
namespace Union
namespace Calendar
open IndependentGuarantee GuarantorLiability

deriving instance DecidableEq for Cover.Rules, BookBank.Contract, BookBank.Ledger

structure Bank (P : Type) where
  entry : BankEntry P
  rates : Cycle entry.rates.calendar
  liability : Cycle entry.rates.responsibility

def fromTables (e : BankEntry P) (r : Table InterestForUse.Day) (l : Table Penalty.Liability) : Bank P :=
  ⟨{e with rates := {e.rates with calendar := r.atDay,responsibility := l.atDay}},r.cycle,l.cycle⟩

variable (x y : Bank P)

def matchesEntry :=
  decide (x.entry.ledger = y.entry.ledger ∧ x.entry.loss = y.entry.loss ∧
    x.entry.established = y.entry.established ∧ x.entry.rates.lastDay = y.entry.rates.lastDay ∧
    x.entry.rates.displacedByPenalty = y.entry.rates.displacedByPenalty ∧
    x.entry.rates.rounding = y.entry.rates.rounding) &&
  decide (compareDays x.rates y.rates = none) &&
  decide (compareDays x.liability y.liability = none)

theorem exact_entry : matchesEntry x y = true ↔ x.entry = y.entry := by
  simp only [matchesEntry,Bool.and_eq_true,decide_eq_true_eq,exact_days]
  rcases x with ⟨⟨a,⟨b,c,d,e,f⟩,g,h⟩,_,_⟩
  rcases y with ⟨⟨i,⟨j,k,l,m,n⟩,o,p⟩,_,_⟩
  simp only [BankEntry.mk.injEq,Interest.mk.injEq]
  exact ⟨fun ⟨⟨⟨a,b,c,d,e,f⟩,g⟩,h⟩ => ⟨a,⟨g,h,d,e,f⟩,b,c⟩,
    fun ⟨a,⟨g,h,d,e,f⟩,b,c⟩ => ⟨⟨⟨a,b,c,d,e,f⟩,g⟩,h⟩⟩

def bankRows : List (Bank P) → List (BankEntry P)
  | [] => []
  | v :: vs =>
    if vs.any (matchesEntry v) then bankRows vs else v.entry :: bankRows vs

open scoped Classical
theorem rows_exact (vs : List (Bank P)) :
    bankRows vs = OrderAudit.distinct (vs.map Bank.entry) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have eq : vs.any (matchesEntry v) = true ↔ v.entry ∈ vs.map Bank.entry := by
      simp only [List.any_eq_true,exact_entry,List.mem_map]
      exact ⟨fun ⟨a,m,e⟩ => ⟨a,m,e.symm⟩,fun ⟨a,m,e⟩ => ⟨a,m,e.symm⟩⟩
    simp only [bankRows,List.map_cons,OrderAudit.distinct,ih,eq]

end Calendar
end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
