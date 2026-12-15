import Audit.BookPromiseTests
namespace Obligations.Audit.BookPromise
open IndependentGuarantee
variable {K P : Type}

open IndependentGuaranteeConsistency (sources quantity_agrees)
variable (r : Feed K) (d : Nat) (q : Quantity K)

def completes (data : Feed K) :=
  ∀ k ∈ sources d q, (data k d).isSome = true ∧
    ∀ v, r k d = some v → data k d = some v

def only (key : K) := ∀ k ∈ sources d q, r k d = none → k = key

theorem single_source (key : K) (one : only r d q key) (n : Nat) :
    certain r q d n = true ↔ ∀ data, completes r d q data → q.eval data d = some n := by
  rw [determined]
  constructor
  · intro h data full
    rw [← h ((data key d).getD 0)]
    apply quantity_agrees
    intro k m
    obtain ⟨ok,same⟩ := full k m
    cases e : r k d with
    | some v => simp [fill,e,same v e]
    | none =>
      have t := one k m e
      subst k
      cases a : data key d <;> simp [fill,a,e] at ok ⊢
  intro h x
  apply h
  intro k _
  simp [fill]
  intro v e; simp [e]

def infer [DecidableEq K] (key : K) :=
  if (sources d q).all (fun k => (r k d).isSome || k == key) then
    let n := value r d 0 q
    if certain r q d n then some n else none
  else none

theorem infer_iff [DecidableEq K] (key : K) (n : Nat) :
    infer r d q key = some n ↔ only r d q key ∧
      ∀ data, completes r d q data → q.eval data d = some n := by
  have guard : ((sources d q).all (fun k => (r k d).isSome || k == key)) = true ↔
      only r d q key := by
    simp only [List.all_eq_true,Bool.or_eq_true,beq_iff_eq,only]
    apply forall_congr'
    intro k
    apply forall_congr'
    intro _
    cases r k d <;> simp
  unfold infer
  rw [← guard]
  split
  next ok =>
    rw [and_iff_right ok,← single_source r d q key (guard.mp ok)]
    simp only
    constructor
    · split
      next h => intro e; cases e; exact h
      next => simp
    intro h
    have e := (determined r q d n).mp h 0
    rw [evaluates,Option.some.injEq] at e
    simp [e,h]
  next bad => simp [bad]

end Obligations.Audit.BookPromise
