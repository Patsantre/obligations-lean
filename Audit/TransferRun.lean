import Audit.TransferEffects

/-! Повторный расчёт после спорной операции. Срез движется по дате
проводки, материалы фиксированы на одну дату для всей цепочки. -/
namespace Obligations.Audit.TransferRun
open ClaimTransfer Priority TransferPriority TransferDelta TransferReplay
open Surety (Moment)
variable {P : Type} [DecidableEq P]

structure Balance where
  due : Nat
  discharged : Nat
  identity : Nat
  received : Nat
  deriving DecidableEq

def balance (p : Standing P) : Balance :=
  ⟨p.assigned,p.discharged,p.byIdentity,p.actuallyReceived⟩

def stable (c : Contest P) (t : Moment) (g : Title P) (p : Standing P) :=
  agreesAt c t g (TransferAsOf.splitFor p g) p ∧
  p.assigned + p.discharged = c.bundle.link.origin.principal ∧ p.byIdentity ≤ p.discharged

def point (c : Contest P) (seen : Moment) (g : Title P) (t : Moment) : Option Balance := do
  let order ← ((race c).atTime t seen).toOption
  if order.first != some g || !(earlier g order.laterGrants) then none else
    let pos ← (TransferAsOf.position c t seen).toOption
    let p ← pos
    if matchesAt c t g (TransferAsOf.splitFor p g) p &&
        decide (p.assigned + p.discharged = c.bundle.link.origin.principal ∧ p.byIdentity ≤ p.discharged)
    then some (balance p) else none

def observed (c : Contest P) (seen : Moment) (g : Title P) (t : Moment) (b : Balance) :=
  ∃ later p, (race c).atTime t seen = .ok ⟨some g,later⟩ ∧ leads g later ∧
    TransferAsOf.position c t seen = .ok (some p) ∧ stable c t g p ∧ balance p = b

theorem point_iff (c : Contest P) (seen : Moment) (g : Title P) (t : Moment) (b : Balance) :
    point c seen g t = some b ↔ observed c seen g t b := by
  constructor
  · intro h
    cases e : (race c).atTime t seen with
    | error err => simp [point,e,Except.toOption] at h
    | ok o =>
      cases o with
      | mk first later =>
        by_cases f : first = some g
        · subst first
          cases a : TransferAsOf.position c t seen with
          | error err => simp [point,e,a,Except.toOption] at h
          | ok p =>
            cases p with
            | none => simp [point,e,a,Except.toOption] at h
            | some p =>
              simp [point,e,a,Except.toOption,earlier_iff,TransferPriority.matches_iff] at h
              split at h
              · contradiction
              rename_i lead
              split at h
              · rename_i yes
                simp only [Bool.and_eq_true,TransferPriority.matches_iff,decide_eq_true_eq] at yes
                exact ⟨later,p,e,(earlier_iff ..).mp (by simpa using lead),a,yes,Option.some.inj h⟩
              contradiction
        simp [point,e,f,Except.toOption] at h
  rintro ⟨later,p,e,h,a,⟨yes,total⟩,rfl⟩
  simp [point,e,a,Except.toOption,(earlier_iff ..).mpr h,(TransferPriority.matches_iff ..).mpr yes,
    total.1,total.2]

def cash (w : Wire P) : Payment P String :=
  match w.event with
  | .pay p | .payAllocated p _ | .forward _ p | .protectedAtOther _ p _ | .paidForDebtor p => p

def direct (g : Title P) (w : Wire P) : Bool :=
  match w.event with
  | .pay p | .payAllocated p 0 => decide (p.recipient = g.recipient)
  | _ => false

structure Line (P : Type) where
  wire : Wire P
  applied : Nat
  unapplied : Nat
  after : Balance
  deriving DecidableEq

def reconciled (g : Title P) (a : Balance) (l : Line P) :=
  a.identity = l.after.identity ∧
  l.after.due + l.applied = a.due ∧
  a.discharged + l.applied = l.after.discharged ∧
  l.applied + l.unapplied = (cash l.wire).quantity ∧
  (direct g l.wire = true →
    l.applied = min a.due (cash l.wire).quantity ∧
    l.after.received = a.received + l.applied)

instance (g : Title P) (a : Balance) (l : Line P) : Decidable (reconciled g a l) := by
  unfold reconciled
  infer_instance

def line (a b : Balance) (w : Wire P) : Line P :=
  let n := a.due - b.due
  ⟨w,n,(cash w).quantity - n,b⟩

theorem determined (g : Title P) (a : Balance) (l : Line P) (ok : reconciled g a l) :
    line a l.after l.wire = l := by
  obtain ⟨_,d,_,m,_⟩ := ok
  cases l
  simp only [line,Line.mk.injEq]
  simp only at d m
  exact ⟨trivial,by omega,by omega,trivial⟩

end Obligations.Audit.TransferRun
