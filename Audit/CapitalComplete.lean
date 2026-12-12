import Audit.CapitalReserve

namespace Obligations.Audit.CapitalComplete
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister CapitalCuts CapitalReview CapitalSweep
open CapitalReserve
variable {K : Type} [DecidableEq K]

private theorem snoc (x r : Row K) (rs : List (Row K)) (m : x ∈ rs ++ [r]) :
    x ∈ rs ∨ x ∈ [r] := by
  induction rs with
  | nil => exact .inr m
  | cons y ys ih =>
    rcases List.mem_cons.mp m with e | e
    · exact .inl (List.mem_cons.mpr (.inl e))
    · exact (ih e).imp (fun h => .tail _ h) id

theorem splitRows (cs : List (Row K)) :
    let p := cs.partition (fun r => r.demand.isSome)
    (∀ r ∈ p.1, ∃ i, r.demand = some i) ∧ (∀ r ∈ p.2, r.demand = none) := by
  let test := fun r : Row K => r.demand.isSome
  have aux (rs a b : List (Row K)) (na : ∀ r ∈ a.reverse, ∃ i, r.demand = some i)
      (nb : ∀ r ∈ b.reverse, r.demand = none) :
      let p := List.partition.loop test rs (a,b)
      (∀ r ∈ p.1, ∃ i, r.demand = some i) ∧ (∀ r ∈ p.2, r.demand = none) := by
    induction rs generalizing a b with
    | nil => exact ⟨na,nb⟩
    | cons r rs ih =>
      cases e : r.demand with
      | none =>
        have q : test r = false := by simp [test,e]
        simp only [List.partition.loop,q]
        apply ih _ _ na
        rw [List.reverse_cons]
        intro x m
        rcases snoc _ _ _ m with hx | hx
        · exact nb x hx
        · simp at hx; exact hx.symm ▸ e
      | some i =>
        have q : test r = true := by simp [test,e]
        simp only [List.partition.loop,q]
        refine ih _ _ ?_ nb
        rw [List.reverse_cons]
        intro x m
        rcases snoc _ _ _ m with hx | hx
        · exact na x hx
        · simp at hx; exact ⟨i,hx.symm ▸ e⟩
  exact aux cs [] [] (by simp) (by simp)

theorem pool_run (ls : Lines K) (cs : List (Row K)) (n : Nat) (ord : Newest ls)
    (freeRows : ∀ r ∈ cs, r.demand = none) (b : Pool ls cs) :
    ∃ out, List.forIn.loop outer cs ⟨ls,n⟩ = .ok out := by
  induction cs generalizing ls n with
  | nil => exact ⟨⟨ls,n⟩,rfl⟩
  | cons r rs ih =>
    have key := freeRows r (.head _)
    rw [List.forIn.loop,post r ls n (pool_room _ _ _ key b)]
    exact ih _ (n+r.amount) (CapitalSweep.ordered _ _ _ ord)
      (fun x m => freeRows x (.tail _ m)) (pool_step _ _ _ key ord b)

theorem both (ls : Lines K) (a b : List (Row K)) (n : Nat) (ord : Newest ls)
    (na : ∀ r ∈ a, ∃ i, r.demand = some i) (nb : ∀ r ∈ b, r.demand = none)
    (h : Budget ls (a ++ b)) : ∃ out, List.forIn.loop outer (a ++ b) ⟨ls,n⟩ = .ok out := by
  induction a generalizing ls n with
  | nil => exact pool_run ls b n ord nb (pooled _ _ h)
  | cons r rs ih =>
    obtain ⟨k,key⟩ := na r (.head _)
    rw [List.cons_append,List.forIn.loop,post r ls n (named_room _ (rs ++ b) _ _ key h)]
    exact ih _ (n+r.amount) (CapitalSweep.ordered _ _ _ ord) (fun x m => na x (.tail _ m))
      (named_step ls (rs ++ b) _ _ key ord h)

theorem success (ls : Lines K) (cs : List (Row K)) (ord : Newest ls.reverse)
    (fit : Fits ls cs) : creditedCapital ls.reverse cs = .ok (sum Reimbursement.amount cs) := by
  have h := initial ls cs fit
  have split := splitRows cs
  have same (v : Row K → Nat) := partition v (fun r => r.demand.isSome) cs
  rw [actual,run]
  generalize he : cs.partition (fun r => r.demand.isSome) = z at split same ⊢
  obtain ⟨a,b⟩ := z
  have shuffled : Budget ls.reverse (a ++ b) := by
    have eq (w : Test K) (v : Row K → Bool) : Enough ls.reverse (a ++ b) w v ↔ Enough ls.reverse cs w v := by
      unfold Enough
      rw [show sum (cost v) (a ++ b) = _ from same (cost v)]
    exact ⟨fun k t => (eq ..).mpr (h.1 k t),fun t u p => (eq ..).mpr (h.2 t u p)⟩
  obtain ⟨out,e⟩ := both _ a b 0 ord split.1 split.2 shuffled
  have total := (outer_bound (fun _ _ => true) (fun _ => true) (fun _ _ _ _ => rfl)
    _ _ _ _ e).2
  rw [Nat.zero_add,show sum Reimbursement.amount (a ++ b) = _ from same _] at total
  cases out
  simp [e,bind,Except.bind,pure,Except.pure] at total ⊢
  exact total

theorem exact_result (ls : Lines K) (cs : List (Row K)) (ord : Newest ls.reverse) (n : Nat) :
    creditedCapital ls.reverse cs = .ok n ↔
      (∃ ps, Legal ls cs ps) ∧ n = sum Reimbursement.amount cs := by
  constructor
  · intro h
    exact ⟨(review_iff ..).mp (accepted _ _ _ h),
      (bound (fun _ _ => true) (fun _ => true) (fun _ _ _ _ => rfl) _ _ _ h).2⟩
  · rintro ⟨plans,rfl⟩
    exact success _ _ ord ((fits_iff ..).mpr plans)

theorem only_error (ls : Lines K) (cs : List (Row K)) (err : Error)
    (h : creditedCapital ls cs = .error err) : err = .repaymentAllocation := by
  have aux (rs : List (Row K)) (xs : Lines K) (n : Nat)
      (bad : List.forIn.loop outer rs ⟨xs,n⟩ = .error err) : err = .repaymentAllocation := by
    induction rs generalizing xs n with
    | nil => contradiction
    | cons r rs ih =>
      by_cases enough : r.amount ≤ sum (fuel r) xs
      · rw [List.forIn.loop,post _ _ _ enough] at bad
        exact ih _ (n+r.amount) bad
      have ne : r.amount - sum (fuel r) xs ≠ 0 := by omega
      have e : outer r ⟨xs,n⟩ = .error .repaymentAllocation := by
        simp [outer,perform,ne,bind,Except.bind,throw,MonadExceptOf.throw]
      rw [List.forIn.loop,e] at bad
      change Except.error _ = _ at bad
      cases bad
      rfl
  rw [actual,run] at h
  generalize cs.partition (fun r => r.demand.isSome) = z at h
  obtain ⟨a,b⟩ := z
  cases e : List.forIn.loop outer (a ++ b) ⟨ls,0⟩ with
  | ok x => cases x; simp [e,bind,Except.bind,pure,Except.pure] at h
  | error er =>
    simp [e,bind,Except.bind] at h
    subst er
    exact aux _ _ _ e

theorem decision (ls : Lines K) (cs : List (Row K)) (ord : Newest ls.reverse) :
    creditedCapital ls.reverse cs = if review ls cs then .ok (sum Reimbursement.amount cs)
      else .error .repaymentAllocation := by
  split
  · rename_i h
    exact success _ _ ord ((fits_iff ..).mpr ((review_iff ..).mp h))
  · rename_i h
    cases e : creditedCapital ls.reverse cs with
    | ok n => exact False.elim (h (accepted _ _ _ e))
    | error err => rw [only_error _ _ _ e]

end Obligations.Audit.CapitalComplete
