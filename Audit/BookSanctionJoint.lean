import Audit.BookSanctionAgreement

namespace Obligations.Audit.BookSanctions
open Consistency Composition BookPayments BookReadings CourtOffsetConsistency
open CalendarPaymentSanctions CourtInterestSettlement Damages
open Surety (Moment)
variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (c : BookPayments.Contract) (h : Horizon) (start : Moment) (b : PaymentAllocation.Amounts)
  (xs : List Transfer) (rs : List Record) (ok : compile c h start b xs = .ok rs)
  (key : PaymentAllocation.Side → Discharge.Target K P) (episode : K)
  (different : BookPayments.distinct key) (d : Interest K P) (r : Profile) (t : Terms K P)

def context : Case K P := ⟨assessInterest c h start b rs key episode d,t,r⟩

local notation "Q" => context c h start b rs key episode d r t
local notation "L" => jointModel c h start b xs rs key episode d r
local notation "A" => BookReadings.assess (date h) r

def integrated :=
  Composition.model L (model Q) Projection.identity Projection.identity
    (fun _ x y => reconciled Q x.2 y ∧
      ∀ day, (tariff Q).incident.breachOn (day+1) = baseAt c start b rs x.1.1 d.side day)

local notation "M" => integrated c h start b xs rs key episode d r t

theorem integrated_valid : (M).admissible A ↔ valid Q :=
  ⟨fun a => a.2.2,fun v => ⟨⟨rfl,⟨in_scope _ _ _ _ _ _ ok,rfl⟩,v.1⟩,rfl,v⟩⟩

theorem combine {x y} (left : Witness L A x) (right : Witness (model Q) (atDate Q) y) :
    Witness M A (x,y) := by
  apply (Composition.witness_iff ..).mpr
  exact ⟨left,right,agree Q x.2 y left.1.2.1 right,fun day => (left.1.2.2.1 day).1⟩

theorem integrated_joint : JointlyRealizable M := by
  intro a v
  have e : a = A := v.1.1
  subst a
  obtain ⟨x,l⟩ := BookPayments.joint c h start b xs rs ok key episode different d r _ v.1
  obtain ⟨y,z⟩ := joint Q _ v.2
  exact ⟨(x,y),combine c h start b xs rs key episode d r t l z⟩

theorem choices (v : valid Q) {x} (left : Witness L A x) (n : Option Nat) :
    (∃ y, Witness M A (x,y) ∧ y.choice = n) ↔ allowed Q n := by
  constructor
  · rintro ⟨y,w,rfl⟩
    exact w.1.2.1
  · intro a
    obtain ⟨y,w,e⟩ := (extend Q v n).mpr a
    exact ⟨y,combine c h start b xs rs key episode d r t left w,e⟩

end Obligations.Audit.BookSanctions
