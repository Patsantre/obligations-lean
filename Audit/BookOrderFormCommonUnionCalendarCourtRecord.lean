import Audit.BookOrderFormCommonUnionCalendarCourtAccount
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
namespace Court
open Damages.DefaultInterest CurrencyClause

def sameHistory (a b : DefaultInterestConsistency.History String P)
    (x : AccountData a.account) (y : AccountData b.account) : Decidable (a = b) := by
  have eq := sameAccount _ _ x y
  cases a; cases b
  simp only [DefaultInterestConsistency.History.mk.injEq]
  dsimp only at eq
  infer_instance

def sameAssessment (a b : Consistency.Assessment (DefaultInterestConsistency.History String P) Unit)
    (x : AccountData a.history.account) (y : AccountData b.history.account) : Decidable (a = b) := by
  have eq := sameHistory _ _ x y
  cases a; cases b
  simp only [Consistency.Assessment.mk.injEq]
  dsimp only at eq
  infer_instance

def sameCase (a b : BookSanctions.Case String P)
    (x : AccountData a.interest.history.account) (y : AccountData b.interest.history.account) : Decidable (a = b) := by
  have eq := sameAssessment _ _ x y
  cases a; cases b
  simp only [BookSanctions.Case.mk.injEq]
  dsimp only at eq
  infer_instance

structure Certified (P : Type) where
  entry : BookSanctions.Case String P
  data : AccountData entry.interest.history.account

def matchesCourt (x y : Certified P) := @decide (x.entry = y.entry) (sameCase _ _ x.data y.data)

theorem exact_court (x y : Certified P) : matchesCourt x y = true ↔ x.entry = y.entry := by
  unfold matchesCourt
  exact @decide_eq_true_iff _ (sameCase _ _ x.data y.data)

def courtRows : List (Certified P) → List (BookSanctions.Case String P)
  | [] => []
  | v :: vs =>
    if vs.any (matchesCourt v) then courtRows vs else v.entry :: courtRows vs

open scoped Classical
theorem courts_exact (vs : List (Certified P)) :
    courtRows vs = OrderAudit.distinct (vs.map Certified.entry) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have eq : vs.any (matchesCourt v) = true ↔ v.entry ∈ vs.map Certified.entry := by
      simp only [List.any_eq_true,exact_court,List.mem_map]
      exact ⟨fun ⟨a,m,e⟩ => ⟨a,m,e.symm⟩,fun ⟨a,m,e⟩ => ⟨a,m,e.symm⟩⟩
    simp only [courtRows,List.map_cons,OrderAudit.distinct,ih,eq]


end Court
end Calendar
end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
