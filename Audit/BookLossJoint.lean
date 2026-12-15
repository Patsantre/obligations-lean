import Audit.BookLossLimit

namespace Obligations.Audit.BookLoss
open Consistency Composition BookPayments BookReadings CourtOffsetConsistency
open CalendarPaymentSanctions CourtInterestSettlement Damages
open Surety (Moment)
variable {K P : Type} [DecidableEq K] [DecidableEq P]
open BookSanctions
variable (q : BookSanctions.Case K P) (ok : valid q)
variable (u : Limit K)

def application (choice : Option Nat) (bound : Nat → Nat) :=
  choice.map fun n => (valuation q u).map fun loss =>
    let i := q.interest.history.accrual.amount
    allocate ⟨i,n,bound (loss.net-i-n)⟩ (payments q)

def consistent (choice : Option Nat) (bound : Nat → Nat) : Prop :=
  match choice with
  | none => application q u choice bound = none
  | some n => match valuation q u with
    | .error e => application q u choice bound = some (.error e)
    | .ok loss => application q u choice bound = some (.ok (reduced q u loss n)) ∧
        jointBalances (hearing q) (restricted q u) n (BookSanctions.account q) {} q.terms.relation =
          .ok (reduced q u loss n)

theorem agree_limit (v : ready q u) {y}
    (w : Witness (LiabilityCapConsistency.model K P) (assessment q u) y) (choice : Option Nat) :
    consistent q u choice y.2 := by
  have b : y.2 = fun n => min n (ceiling q u) := w.1.2.1
  rw [b]
  cases choice with
  | none => rfl
  | some n =>
    unfold consistent application
    cases e : valuation q u with
    | error err => rfl
    | ok loss => exact ⟨rfl,calculate q ok u v loss e n⟩

variable (c : BookPayments.Contract) (h : Horizon) (start : Moment) (b : PaymentAllocation.Amounts)
  (xs : List Transfer) (rs : List Record) (compiled : compile c h start b xs = .ok rs)
  (key : PaymentAllocation.Side → Discharge.Target K P) (episode : K)
  (different : BookPayments.distinct key) (d : Interest K P) (r : Profile) (t : BookSanctions.Terms K P)

local notation "Q" => BookSanctions.context c h start b rs key episode d r t
local notation "M" => integrated c h start b xs rs key episode d r t
local notation "A" => BookReadings.assess (date h) r

def damages :=
  Composition.model M full Projection.identity
    (⟨fun _ => (baseline Q).history,fun _ => ()⟩ : Projection Unit Profile _ Unit)
    (fun _ _ y => y = position Q)

local notation "D" => damages c h start b xs rs key episode d r t

theorem attach {x} (v : valid Q) (w : Witness M A x) :
    Witness D A (x,position Q) := by
  apply (Composition.witness_iff ..).mpr
  exact ⟨w,(exact_result Q v _).mpr rfl,rfl⟩

theorem damages_joint : JointlyRealizable D := by
  intro a v
  have e : a = A := v.1.1.1
  subst a
  obtain ⟨x,w⟩ := integrated_joint c h start b xs rs compiled key episode different d r t _ v.1
  exact ⟨_,attach c h start b xs rs key episode d r t v.1.2.2 w⟩

def limited :=
  Composition.model D (LiabilityCapConsistency.model K P) Projection.identity
    (⟨fun _ => (assessment Q u).history,fun _ => ()⟩ : Projection Unit Profile _ Unit)
    (fun _ x y => consistent Q u x.1.2.choice y.2)

local notation "B" => limited u c h start b xs rs key episode d r t

theorem limited_valid : (B).admissible A ↔ valid Q ∧ ready Q u := by
  constructor
  · exact fun v => ⟨v.1.1.2.2,v.2⟩
  · rintro ⟨v,z⟩
    exact ⟨⟨(integrated_valid c h start b xs rs compiled key episode d r t).mpr v,
      supported Q v⟩,z⟩

theorem extend_limit {x} (v : valid Q) (z : ready Q u) (w : Witness M A x) :
    ∃ y, Witness B A ((x,position Q),y) := by
  obtain ⟨y,p⟩ := LiabilityCapConsistency.limit_realizable _ z
  refine ⟨y,(Composition.witness_iff ..).mpr ?_⟩
  exact ⟨attach c h start b xs rs key episode d r t v w,p,agree_limit Q v u z p _⟩

theorem limited_joint : JointlyRealizable B := by
  intro a v
  have e : a = A := v.1.1.1.1
  subst a
  obtain ⟨x,w⟩ := integrated_joint c h start b xs rs compiled key episode different d r t _ v.1.1
  obtain ⟨y,p⟩ := extend_limit u c h start b xs rs key episode d r t v.1.1.2.2 v.2 w
  exact ⟨_,p⟩

end Obligations.Audit.BookLoss
