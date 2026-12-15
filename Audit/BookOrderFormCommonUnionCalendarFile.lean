import Audit.BookOrderFormCommonUnionCalendarPayment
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

def paymentRows : List (Payment P) → List (ConsecutivePayments String P)
  | [] => []
  | v :: vs =>
    if vs.any (matchesPayment v) then paymentRows vs else v.entry :: paymentRows vs

structure File (P : Type) where
  payments : List (Payment P)
  banks : List (Bank P)
  reports : List S
  differences : Sheet P

def rawFile (courts : List (BookSanctions.Case String P)) (file : File P) : Archive P :=
  ⟨⟨file.payments.map Payment.entry,file.reports⟩,file.banks.map Bank.entry,courts,file.differences⟩

attribute [local instance] bankEq sheetEq instDecidableEqS
variable (courts : List (BookSanctions.Case String P)) (parts : I → File P)
  (req : I → Request P B) (early : Early) (xs : I → Loaded P B)
  (ids : List I)
local notation "sources" => fun i => rawFile courts (parts i)

def assembleFiles : Archive P :=
  ⟨⟨paymentRows (ids.bind fun i => (parts i).payments),
     sales (ids.bind fun i => (parts i).reports)⟩,
    bankRows (ids.bind fun i => (parts i).banks),courts,
    OrderAudit.distinct (ids.bind fun i => (parts i).differences)⟩

open scoped Classical
theorem payments_exact (vs : List (Payment P)) :
    paymentRows vs = OrderAudit.distinct (vs.map Payment.entry) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have eq : vs.any (matchesPayment v) = true ↔ v.entry ∈ vs.map Payment.entry := by
      simp only [List.any_eq_true,exact_payment,List.mem_map]
      exact ⟨fun ⟨a,m,e⟩ => ⟨a,m,e.symm⟩,fun ⟨a,m,e⟩ => ⟨a,m,e.symm⟩⟩
    simp only [paymentRows,List.map_cons,OrderAudit.distinct,ih,eq]

theorem map_rows {X Y : Type} (ls : I → List X) (f : X → Y) :
    (ids.bind ls).map f = ids.bind (fun i => (ls i).map f) := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    change (ls i ++ ids.bind ls).map f = (ls i).map f ++ ids.bind _
    rw [List.map_append,ih]

theorem assembled :
    assembleFiles courts parts ids = {combined sources ids with courts := courts} := by
  unfold assembleFiles
  rw [payments_exact,rows_exact,map_rows,map_rows]
  rfl

end Calendar
end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
