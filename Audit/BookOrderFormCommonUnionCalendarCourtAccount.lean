import Audit.BookOrderFormCommonUnionCalendarCourtDelay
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

structure IncidentData (i : Penalty.Incident String P) where
  breach : Cycle i.breachOn
  liable : Cycle i.responsibleOn

def sameIncident (a b : Penalty.Incident String P) (x : IncidentData a) (y : IncidentData b) :
    Decidable (a = b) := by
  have br := decidable_of_iff _ (exact_days x.breach y.breach)
  have li := decidable_of_iff _ (exact_days x.liable y.liable)
  cases a; cases b
  simp only [Penalty.Incident.mk.injEq]
  dsimp only at br li
  infer_instance

structure AccountData (a : Damages.DefaultInterest.Account String P) where
  incident : IncidentData a.incident
  rates : RateData a.rates
  special : Optional SpecialData a.special
  delay : Optional Changes a.baseDuringDelay

def sameAccount (a b : Damages.DefaultInterest.Account String P) (x : AccountData a) (y : AccountData b) :
    Decidable (a = b) := by
  have inc := sameIncident _ _ x.incident y.incident
  have rates := decidable_of_iff _ (rates_exact _ _ x.rates y.rates)
  have sp := compareOption (C := SpecialData) sameSpecial special_exact _ _ x.special y.special
  have de := compareOption (C := Changes) sameChanges changes_exact _ _ x.delay y.delay
  cases a; cases b
  simp only [Damages.DefaultInterest.Account.mk.injEq]
  dsimp only at inc rates sp de
  infer_instance

end Court
end Calendar
end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
