import Audit.FormationTransfer

namespace Obligations.Audit.FormationTransfer
open Formation ClaimTransfer ClaimTransfer.Future
open Surety (Moment)
open Consistency Composition
variable {P : Type} [DecidableEq P]

structure Split (P : Type) where
  stage : Stage
  holder : P
  share : Nat
  retained : Nat
  discharged : Nat
  passed : Bool

def read (o : Origin P) (u : TermsFor P) (t : Moment) : Option (Split P) := do
  let snap ← (u.deal.atTime (right o u) u.entries t t u.limits).toOption
  let f ← snap.file
  if f.claim.quantity != o.principal then none else
    let a ← (f.atTime t).toOption
    return ⟨snap.stage,a.holder,a.holderBalance,a.retained,a.discharged,a.finding.passes⟩

theorem readSound (o : Origin P) (u : TermsFor P) (t : Moment) (x : Split P)
    (h : read o u t = some x) :
    u.deal.stage (right o u) u.entries.register t t = .ok x.stage ∧
    x.share + x.retained + x.discharged = o.principal := by
  unfold read at h
  cases snap : u.deal.atTime (right o u) u.entries t t u.limits with
  | error e => simp [snap,Except.toOption] at h
  | ok z =>
    have stage : u.deal.stage (right o u) u.entries.register t t = .ok z.stage := by
      unfold Deal.atTime at snap
      cases eq : u.deal.stage (right o u) u.entries.register t t with
      | error e => simp [eq,bind,Except.bind] at snap
      | ok s =>
        simp only [eq,bind,Except.bind,pure,Except.pure] at snap
        split at snap
        · cases snap; rfl
        split at snap
        · contradiction
        split at snap <;> cases snap
        rfl
    cases file : z.file with
    | none => simp [snap,file,Except.toOption] at h
    | some f =>
      by_cases q : f.claim.quantity = o.principal
      · cases aeq : f.atTime t with
        | error e => simp [snap,file,q,aeq,Except.toOption] at h
        | ok a =>
          simp [snap,file,q,aeq,Except.toOption] at h
          subst x
          refine ⟨stage,?_⟩
          change a.holderBalance + a.retained + a.discharged = _
          rw [Account.holderBalance,Nat.sub_add_cancel a.withinRemaining,a.balanced,q]
      · simp [snap,file,q,Except.toOption] at h

def reconcile (o : Origin P) (u : TermsFor P) (t : Moment) (n : Nat) : Option (Split P) :=
  (read o u t).filter (fun x => x.share + x.retained == n)

def agrees (o : Origin P) (u : TermsFor P) (t : Moment) (n : Nat) (x : Split P) :=
  read o u t = some x ∧ x.share + x.retained = n ∧ n + x.discharged = o.principal ∧
  Witness (model P) ⟨source o u,t,t,()⟩ x.stage ∧
  ∀ e, u.deal.stage {right o u with exercise := e} u.entries.register t t = .ok x.stage

theorem exact (o : Origin P) (u : TermsFor P) (t : Moment) (n : Nat) (x : Split P)
    (ok : supported o u t) :
    reconcile o u t n = some x ↔ agrees o u t n x := by
  have eq : reconcile o u t n = some x ↔ read o u t = some x ∧ x.share + x.retained = n := by
    unfold reconcile
    cases read o u t with
    | none => simp [Option.filter]
    | some y =>
      by_cases h : y.share + y.retained = n
      · simp [Option.filter,h]; intro e; subst x; exact h
      · simp [Option.filter,h]; intro e; subst x; exact h
  rw [eq]
  constructor
  · rintro ⟨h,rfl⟩
    obtain ⟨stage,w,all⟩ := registered o u t ok
    obtain ⟨get,amount⟩ := readSound o u t x h
    have same : x.stage = stage := Except.ok.inj (get.symm.trans (all u.exercise))
    exact ⟨h,rfl,amount,same.symm ▸ w,fun e => (all e).trans (congrArg Except.ok same.symm)⟩
  exact fun h => ⟨h.1,h.2.1⟩

end Obligations.Audit.FormationTransfer
