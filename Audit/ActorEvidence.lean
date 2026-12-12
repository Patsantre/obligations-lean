import Audit.PerformerConsistency
import Audit.ResponsibilityConsistency
import Audit.DatedJoin

namespace Obligations.Audit.ActorEvidence
open PerformanceActors Damages Consistency Composition
open Surety (Moment)
open PerformerConsistency (History)

variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (x : Conduct K P) (cut known : Moment)

def direct : Option K := do
  let law ← x.directRule
  if law.applies.atTime known = some true then some law.provision else none

def entered := x.service.role ≠ .thirdParty .absent

private theorem facts (a b c : Option Bool)
    (pos : [a,b,c].contains (some false) = false) (seen : [a,b,c].contains none = false) :
    a = some true ∧ b = some true ∧ c = some true := by
  cases a with
  | none => contradiction
  | some a =>
    cases b with
    | none => cases a <;> contradiction
    | some b =>
      cases c with
      | none => cases a <;> cases b <;> contradiction
      | some c => cases a <;> cases b <;> cases c <;> first | exact ⟨rfl,rfl,rfl⟩ | contradiction

theorem admissible (out : Attribution K P) (role : entered x)
    (ok : x.resolve cut known = .ok (some out)) :
    (PerformerConsistency.model K P).admissible ⟨⟨x,direct x known⟩,cut,known,()⟩ := by
  simp only [Conduct.resolve,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at ok
  split at ok
  · cases ok
  rename_i dates
  split at ok
  · cases ok
  rename_i start
  split at ok
  · cases ok
  rename_i distinct
  split at ok
  · cases ok
  rename_i service
  simp at dates start distinct service
  split at ok
  · cases ok
  rename_i positive
  split at ok
  · cases ok
  rename_i proven
  simp at positive proven
  obtain ⟨e,i,c⟩ := facts _ _ _ positive proven
  obtain ⟨⟨⟨⟨⟨a,b⟩,d⟩,p⟩,u⟩,v⟩ := service
  refine ⟨dates.1.1,dates.1.2,dates.2,start,distinct.1,distinct.2,a,b,d,p,u,v,e,i,c,?_⟩
  dsimp only
  cases r : x.service.role with
  | employee => trivial
  | thirdParty entrust =>
    have ne : entrust ≠ .absent := fun eq => role (by rw [r,eq])
    refine ⟨ne,?_⟩
    cases law : x.directRule with
    | none => simp [direct,law]
    | some rule =>
      simp only [r,(beq_eq_false_iff_ne _ _).mpr ne,Bool.false_eq_true,if_false,law] at ok
      split at ok
      · cases ok
      rename_i scope
      simp at scope
      cases applies : rule.applies.atTime known with
      | none => simp [applies] at ok
      | some yes =>
        refine ⟨scope.1,scope.2,yes,applies,?_⟩
        cases yes <;> simp [direct,law,applies]

theorem witness (out : Attribution K P) (role : entered x)
    (read : x.resolve cut known = .ok (some out)) :
    Witness (PerformerConsistency.model K P) ⟨⟨x,direct x known⟩,cut,known,()⟩ out := by
  have valid := admissible x cut known out role read
  obtain ⟨v,w⟩ := PerformerConsistency.actor_realizable ⟨⟨x,direct x known⟩,cut,known,()⟩ valid
  have found := PerformerConsistency.resolve_actor ⟨x,direct x known⟩ cut known valid
  have eq : out = v := (Option.some.inj (Except.ok.inj (read.symm.trans found))).trans w.1.symm
  exact eq.symm ▸ w

variable (original target : Ref K P) (acts : List (Conduct K P))

def inspect : Except (Issue K) Unit :=
  if x.ref != original then .error .scope else
  if acts.any (fun y => y.id == x.id && y != x) then .error (.conflictingEntry x.id) else
  if x.service.role == .thirdParty .absent then .error .scope else
  match x.resolve cut known with
  | .error e => .error e
  | .ok none => .error .scope
  | .ok (some out) =>
    if out.claim != target then .error .scope else .ok ()

def linked :=
  x.ref = original ∧ (∀ y ∈ acts, y.id = x.id → y = x) ∧ entered x ∧
  ∃ out, x.resolve cut known = .ok (some out) ∧ out.claim = target

theorem inspect_iff :
    inspect x cut known original target acts = .ok () ↔ linked x cut known original target acts := by
  have unique : acts.any (fun y => y.id == x.id && y != x) = false ↔
      ∀ y ∈ acts, y.id = x.id → y = x := by
    rw [← Bool.not_eq_true,List.any_eq_true]
    simp
  unfold linked
  rw [← unique]
  by_cases orig : x.ref = original
  · by_cases dup : acts.any (fun y => y.id == x.id && y != x) = true
    · simp [inspect,orig,dup,throw,MonadExceptOf.throw]
    · have diff := Bool.eq_false_iff.mpr dup
      by_cases permit : x.service.role = .thirdParty .absent
      · simp [inspect,orig,diff,permit,entered,throw,MonadExceptOf.throw]
      · cases found : x.resolve cut known with
        | error err => simp [inspect,orig,diff,permit,found,bind,Except.bind]
        | ok o =>
          cases o with
          | none => simp [inspect,orig,diff,permit,found,bind,Except.bind,throw,MonadExceptOf.throw]
          | some val =>
            by_cases eq : val.claim = target <;>
              simp [inspect,orig,diff,permit,found,entered,eq,bind,Except.bind,throw,MonadExceptOf.throw,pure,Except.pure]
  · simp [inspect,orig,throw,MonadExceptOf.throw]

def check : List (Conduct K P) → Except (Issue K) Unit
  | [] => .ok ()
  | a :: rest => do
    inspect a cut known original target acts
    check rest

theorem check_iff (xs : List (Conduct K P)) :
    check cut known original target acts xs = .ok () ↔
      ∀ y ∈ xs, linked y cut known original target acts := by
  induction xs with
  | nil => simp [check]
  | cons y ys ih =>
    rw [List.forall_mem_cons,← ih,← inspect_iff]
    cases v : inspect y cut known original target acts with
    | error err => simp [check,v,bind,Except.bind]
    | ok u => cases u; simp [check,v,bind,Except.bind]

end Obligations.Audit.ActorEvidence
