import Audit.BookOrderFormCommonUnionCalendarBank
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
deriving instance DecidableEq for Surety.Scope, Surety.Receipt, Surety.DemandFacts
deriving instance DecidableEq for PerformanceTerm.Calendar, PerformanceTerm.Allowance,
  PerformanceTerm.Ruling, PerformanceTerm.Trigger, PerformanceTerm.Term
deriving instance DecidableEq for Security.Installments, Security.LoanStatus

def coversEq (f g : Component → Bool) : Decidable (f = g) :=
  decidable_of_iff (f .principal = g .principal ∧ f .interest = g .interest ∧
    f .penalty = g .penalty ∧ f .damages = g .damages ∧ f .courtCosts = g .courtCosts)
    ⟨fun ⟨a,b,c,d,e⟩ => by funext k; cases k <;> assumption,fun h => by rw [h]; simp⟩

def sameTerms (a b : Surety.Terms String P) (u : Cycle a.activeOn) (v : Cycle b.activeOn) :
    Decidable (a = b) := by
  cases a
  cases b
  simp only [Surety.Terms.mk.injEq]
  letI : DecidableEq (Component → Bool) := coversEq
  have act := decidable_of_iff _ (exact_days u v)
  dsimp only at act
  infer_instance

structure Payment (P : Type) where
  entry : ConsecutivePayments String P
  active : Cycle entry.opening.terms.activeOn

def sameOpening (a b : RecoveryFile String P) (u : Cycle a.terms.activeOn)
    (v : Cycle b.terms.activeOn) : Decidable (a = b) := by
  have terms := sameTerms _ _ u v
  cases a
  cases b
  simp only [RecoveryFile.mk.injEq]
  dsimp only at terms
  infer_instance

def samePayment (a b : ConsecutivePayments String P) (u : Cycle a.opening.terms.activeOn)
    (v : Cycle b.opening.terms.activeOn) : Decidable (a = b) := by
  have opening := sameOpening _ _ u v
  cases a
  cases b
  simp only [ConsecutivePayments.mk.injEq]
  dsimp only at opening
  infer_instance

def matchesPayment (x y : Payment P) :=
  @decide (x.entry = y.entry) (samePayment _ _ x.active y.active)

theorem exact_payment (x y : Payment P) : matchesPayment x y = true ↔ x.entry = y.entry := by
  simp only [matchesPayment,decide_eq_true_eq]

end Calendar
end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
