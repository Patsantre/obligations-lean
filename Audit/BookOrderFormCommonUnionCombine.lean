import Audit.BookOrderFormCommonUnionSafety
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
variable (db : I → Archive P) (ids : List I) (early : Early) (x : Loaded P B)

def concatenate : Archive P :=
  ⟨⟨ids.bind (fun i => (db i).journal.payments),ids.bind (fun i => (db i).journal.sales)⟩,
    ids.bind (fun i => (db i).banks),ids.bind (fun i => (db i).courts),
    ids.bind (fun i => (db i).amounts)⟩

theorem included (i : I) (m : i ∈ ids) : Includes (db i) (concatenate db ids) :=
  ⟨fun _ h => (Composition.member_bind ..).mpr ⟨i,m,h⟩,
   fun _ h => (Composition.member_bind ..).mpr ⟨i,m,h⟩,
   fun _ h => (Composition.member_bind ..).mpr ⟨i,m,h⟩,
   fun _ h => (Composition.member_bind ..).mpr ⟨i,m,h⟩,
   fun _ h => (Composition.member_bind ..).mpr ⟨i,m,h⟩⟩

theorem safe_all (ok : ∀ i, Safe (db i) early x) : Safe (concatenate db ids) early x := by
  constructor
  · intro v m
    obtain ⟨i,_,h⟩ := (Composition.member_bind ..).mp m
    exact (ok i).payments v h
  · intro v m
    obtain ⟨i,_,h⟩ := (Composition.member_bind ..).mp m
    exact (ok i).sales v h
  · intro v m
    obtain ⟨i,_,h⟩ := (Composition.member_bind ..).mp m
    exact (ok i).banks v h
  · intro v m
    obtain ⟨i,_,h⟩ := (Composition.member_bind ..).mp m
    exact (ok i).courts v h
  intro n e m k
  obtain ⟨i,_,h⟩ := (Composition.member_bind ..).mp k
  exact (ok i).amounts n e m h

variable (ar : Archive P)
local instance bankEq : DecidableEq (BankId P) := fun _ _ => inferInstance
local instance sheetEq : DecidableEq (BankId P × Int) := fun _ _ => inferInstance

attribute [local instance] instDecidableEqS
open scoped Classical
noncomputable def collapse : Archive P := by
  exact ⟨⟨OrderAudit.distinct ar.journal.payments,sales ar.journal.sales⟩,
    OrderAudit.distinct ar.banks,OrderAudit.distinct ar.courts,OrderAudit.distinct ar.amounts⟩

theorem retained (sub : Archive P) (inc : Includes sub ar) : Includes sub (collapse ar) := by
  exact ⟨fun _ m => (OrderAudit.member ..).mpr (inc.payments _ m),
    fun _ m => by unfold collapse sales; exact (OrderAudit.member ..).mpr (inc.sales _ m),
    fun _ m => (OrderAudit.member ..).mpr (inc.banks _ m),
    fun _ m => (OrderAudit.member ..).mpr (inc.courts _ m),
    fun _ m => (OrderAudit.member ..).mpr (inc.amounts _ m)⟩

end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
