import Audit.BookLossFault

namespace Obligations.Audit.BookLoss
open Consistency Composition BookPayments BookReadings CourtOffsetConsistency
open CalendarPaymentSanctions CourtInterestSettlement Damages
open Surety (Moment)
variable {K P : Type} [DecidableEq K] [DecidableEq P]
open BookSanctions
variable (q : BookSanctions.Case K P) (ok : valid q)
variable (u : Limit K)
variable (c : BookPayments.Contract) (h : Horizon) (start : Moment) (b : PaymentAllocation.Amounts)
  (xs : List Transfer) (rs : List Record) (compiled : compile c h start b xs = .ok rs)
  (key : PaymentAllocation.Side → Discharge.Target K P) (episode : K)
  (different : BookPayments.distinct key) (d : Interest K P) (r : Profile) (t : BookSanctions.Terms K P)

local notation "Q" => BookSanctions.context c h start b rs key episode d r t
local notation "M" => integrated c h start b xs rs key episode d r t
local notation "A" => BookReadings.assess (date h) r
local notation "B" => limited u c h start b xs rs key episode d r t
variable (j : CreditorFaultConsistency.History K P) (a : FullDamagesConsistency.History K P)

private theorem restrict_domain {H S N C F O : Type} (m : Model H S N C F O)
    (p : Assessment H S → Prop) (s : Assessment H S) (x : O) :
    Witness m s x → Witness {m with admissible := p} s x := fun w => w

def reviewModel :=
  let m := Composition.model B (CreditorFaultConsistency.model K P) Projection.identity
    (⟨fun _ => j,fun _ => ()⟩ : Projection Unit Profile _ Unit)
    (fun _ _ y => y = finding Q j ∧ (Q).interest.history.loss.net = j.order.remaining ∧
      j.prior + y.2 = j.order.base - (Q).interest.history.loss.net)
  let both := Composition.model m (FullDamagesConsistency.model K P (K × Nat)) Projection.identity
    (⟨fun _ => a,fun _ => ()⟩ : Projection Unit Profile _ Unit)
    (fun _ x p => p.1.net = j.net ∧ p.2 = j.net - (payments Q).damages ∧
      (Q).interest.history.loss = LossReview.reduce p.1 x.2.2)
  {both with admissible := fun s => (B).admissible s ∧ linked Q j ∧
    (baseline Q).history.creditorConduct = [j.review] ∧ a.file = beforeReview Q ∧
    (FullDamagesConsistency.model K P (K × Nat)).admissible ⟨a,s.cut,s.knownThrough,()⟩}

local notation "R" => reviewModel u c h start b xs rs key episode d r t j a

theorem attach_review (v : (R).admissible A) {x} (w : Witness B A x) :
    ∃ base, Witness R A ((x,finding Q j),(base,j.net - (payments Q).damages)) := by
  obtain ⟨input,link,single,same,fullInput⟩ := v
  have good : valid Q := input.1.1.2.2
  obtain ⟨base,prior,net,loss⟩ := before_registered Q good j link single a same fullInput
  obtain ⟨f,remaining,total⟩ := fault Q good j link
  refine ⟨base,?_⟩
  unfold reviewModel
  dsimp only
  apply restrict_domain
  apply (Composition.witness_iff ..).mpr
  exact ⟨(Composition.witness_iff ..).mpr ⟨w,f,rfl,remaining,total⟩,prior,net,rfl,loss⟩

theorem joint : JointlyRealizable R := by
  intro s v
  have e : s = A := v.1.1.1.1.1
  subst s
  obtain ⟨x,w⟩ := limited_joint u c h start b xs rs compiled key episode different d r t _ v.1
  obtain ⟨base,p⟩ := attach_review u c h start b xs rs key episode d r t j a v w
  exact ⟨_,p⟩

theorem prior_and_current {out} (w : Witness R A out) :
    out.2.1.net = j.net ∧ out.2.2 = j.net - (payments Q).damages ∧
    (Q).interest.history.loss = LossReview.reduce out.2.1 out.1.2.2 ∧
    (Q).interest.history.loss.net = j.order.remaining ∧
    j.prior + out.1.2.2 = j.order.base - (Q).interest.history.loss.net :=
  ⟨w.1.2.2.1,w.1.2.2.2.1,w.1.2.2.2.2,w.1.1.2.2.2⟩

end Obligations.Audit.BookLoss
