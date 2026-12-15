import Audit.BookLossJoint

namespace Obligations.Audit.BookLoss
open Consistency Composition BookPayments BookReadings CourtOffsetConsistency
open CalendarPaymentSanctions CourtInterestSettlement Damages
open Surety (Moment)
variable {K P : Type} [DecidableEq K] [DecidableEq P]
open BookSanctions
variable (q : BookSanctions.Case K P) (ok : valid q)
variable (u : Limit K)
open Paragraphs

theorem registered :
    Specializes (FullDamagesConsistency.model K P (K × Nat)) (entry ⟨.liability,0⟩).statement ∧
    Specializes (LiabilityCapConsistency.model K P) (entry ⟨.liability,8⟩).statement :=
  ⟨.typeArg K (.typeArg P (.arg (inferInstance : DecidableEq K)
    (.arg (inferInstance : DecidableEq P) (.typeArg (K × Nat) .direct)))),
   .typeArg K (.typeArg P (.arg (inferInstance : DecidableEq K)
    (.arg (inferInstance : DecidableEq P) .direct)))⟩

variable (c : BookPayments.Contract) (h : Horizon) (start : Moment) (b : PaymentAllocation.Amounts)
  (xs : List Transfer) (rs : List Record) (compiled : compile c h start b xs = .ok rs)
  (key : PaymentAllocation.Side → Discharge.Target K P) (episode : K)
  (different : BookPayments.distinct key) (d : Interest K P) (r : Profile) (t : BookSanctions.Terms K P)

local notation "Q" => BookSanctions.context c h start b rs key episode d r t
local notation "M" => integrated c h start b xs rs key episode d r t
local notation "A" => BookReadings.assess (date h) r
local notation "B" => limited u c h start b xs rs key episode d r t
local notation "L" => jointModel c h start b xs rs key episode d r

theorem registered_loss {out} (w : Witness B A out)
    (a : FullDamagesConsistency.History K P) (same : a.file = (Q).interest.history.file)
    (v : (FullDamagesConsistency.model K P (K × Nat)).admissible ⟨a,h.cut,h.known,()⟩)
    (ok : valid Q) :
    ∃ x, out.1.2 = .ok x ∧ Witness (FullDamagesConsistency.model K P (K × Nat))
      ⟨a,h.cut,h.known,()⟩ x := by
  obtain ⟨x,p⟩ := FullDamagesConsistency.damages_realizable _ v
  exact ⟨x,w.1.1.2.2.trans ((legacy Q ok a same v x).mp p).symm,p⟩

theorem unique_extension {x y z p p' f f'}
    (w : Witness B A (((x,y),p),f)) (w' : Witness B A (((x,z),p'),f'))
    (e : y.choice = z.choice) : y = z ∧ p = p' ∧ f = f' := by
  have a := ((Composition.witness_iff ..).mp w)
  have b' := ((Composition.witness_iff ..).mp w')
  have left := (Composition.witness_iff ..).mp ((Composition.witness_iff ..).mp a.1).1
  have right := (Composition.witness_iff ..).mp ((Composition.witness_iff ..).mp b'.1).1
  exact ⟨BookSanctions.unique Q left.2.1 right.2.1 e,
    w.1.1.2.2.trans w'.1.1.2.2.symm,
    Prod.ext (a.2.1.1.1.trans b'.2.1.1.1.symm) (a.2.1.1.2.1.trans b'.2.1.1.2.1.symm)⟩

theorem exact_domain (v : valid Q) (z : ready Q u) {x} (w : Witness L A x) :
    ∃ bounds, domain Q = .ok bounds ∧ ∀ n, bounds.admits n ↔
      ∃ y p f, Witness B A (((x,y),p),f) ∧ y.choice = n := by
  obtain ⟨bounds,read,exactly⟩ := domain_exact Q v
  refine ⟨bounds,read,?_⟩
  intro n
  rw [← exactly,← choices c h start b xs rs key episode d r t v w n]
  constructor
  · rintro ⟨y,a,e⟩
    obtain ⟨f,p⟩ := extend_limit u c h start b xs rs key episode d r t v z a
    exact ⟨y,_,f,p,e⟩
  · rintro ⟨y,p,f,a,e⟩
    exact ⟨y,((Composition.witness_iff ..).mp ((Composition.witness_iff ..).mp a).1).1,e⟩

end Obligations.Audit.BookLoss
