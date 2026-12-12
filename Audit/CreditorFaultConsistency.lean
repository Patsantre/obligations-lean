import Obligations.CreditorConduct
import Obligations.Consistency

namespace Obligations.Audit.CreditorFaultConsistency
open Damages CreditorConduct Consistency
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)

inductive Basis where
  | shared (a b c : Evidence)
  | increase (a b : Evidence)
  | mitigation (a b c : Evidence)

def Basis.reason : Basis → Reason
  | .shared a b c => .sharedBreach a b c
  | .increase a b => .increasedLoss a b
  | .mitigation a b c => .couldMitigate a b c

def Basis.power : Basis → Power
  | .shared .. => .mustReduce
  | _ => .mayReduce

structure History (K P : Type) where
  review : Review K P
  basis : Basis
  order : Order
  net : Nat
  prior : Nat

private def supported (h : History K P) (cut known : Moment) : Prop :=
  let r := h.review
  let o := h.order
  r.reasons = [h.basis.reason] ∧ r.target = .allDamages ∧
  h.basis.reason.established ((r.evidenceClosed.filter (fun t => !known.before t)).getD known) = some true ∧
  known.before cut = false ∧ r.throughTime.before r.ref.occurred = false ∧
  r.evidenceClosed.any (·.before r.throughTime) = false ∧ o.known.before r.throughTime = false ∧
  r.evidenceClosed.any (o.known.before ·) = false ∧ cut.before r.throughTime = false ∧
  known.before o.known = false ∧ r.order = some o ∧ o.base = h.net + h.prior ∧
  h.net + h.prior ≠ 0 ∧ o.remaining ≤ h.net ∧
  (h.basis.power = .mustReduce → o.remaining ≠ h.net + h.prior)

theorem power_and_amount [DecidableEq K] [DecidableEq P] (h : History K P) (cut known : Moment)
    (ok : supported h cut known) :
    h.review.power known = h.basis.power ∧
    h.review.deduction h.review.ref h.review.currency cut known h.net h.prior =
      .ok (h.net - h.order.remaining) ∧
    h.order.base - h.order.remaining = h.prior + (h.net - h.order.remaining) := by
  obtain ⟨reasons,target,proved,dated,start,closed,afterScope,afterClose,scope,visible,
    order,base,pos,bound,strict⟩ := ok
  have p : h.review.power known = h.basis.power := by
    cases b : h.basis <;> simp [b,Basis.reason] at proved reasons <;>
      simp [Review.power,reasons,target,Basis.power,proved,Id.run]
  refine ⟨p,orderedDeduction _ _ _ _ _ _ dated start closed afterScope afterClose scope visible
    order base pos bound ?_,by omega⟩
  cases b : h.basis <;> simp_all [Basis.power]

inductive Finding (K : Type) where
  | authority (v : Power)
  | extra (v : Except (Issue K) Nat)

def model (K P : Type) [DecidableEq K] [DecidableEq P] :
    Model (History K P) Unit Unit Unit (Finding K) (Power × Nat) where
  admissible a := supported a.history a.cut a.knownThrough
  possible a o := o.1 = a.history.basis.power ∧
    o.2 = a.history.net - a.history.order.remaining ∧
    a.history.prior + o.2 = a.history.order.base - a.history.order.remaining
  derives a _ _ f := match f with
    | .authority v => v = a.history.review.power a.knownThrough
    | .extra v => v = a.history.review.deduction a.history.review.ref a.history.review.currency
        a.cut a.knownThrough a.history.net a.history.prior
  satisfies o _ f := match f with
    | .authority v => v = o.1
    | .extra v => v = .ok o.2
  gap _ _ := False

theorem credit_realizable [DecidableEq K] [DecidableEq P] : JointlyRealizable (model K P) := by
  intro a ok
  obtain ⟨p,d,total⟩ := power_and_amount a.history a.cut a.knownThrough ok
  refine ⟨(_, _),⟨rfl,rfl,total.symm⟩,?_⟩
  intro _ _ f law
  cases f with
  | authority _ => exact law.trans p
  | extra _ => exact law.trans d

end Obligations.Audit.CreditorFaultConsistency
