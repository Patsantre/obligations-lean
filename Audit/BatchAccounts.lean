import Audit.BatchIdentity
import Audit.SetoffTargetBalance

namespace Obligations.Audit.BatchAccounts
open BatchDelta Setoff Discharge SetoffPostingConsistency SetoffTargetBalance
open Surety (Moment)
variable {P : Type} [DecidableEq P]
variable (n : Notice P) (k : Target String P)

def Balanced (rs : List (Record String P)) :=
  2 * volume n.id (rs.filter (·.target == k)) =
    if n.active.target = k ∨ n.passive.target = k then volume n.id rs else 0

theorem initial (rs : List (Record String P)) (zero : volume n.id rs = 0) : Balanced n k rs := by
  have le : volume n.id (rs.filter (·.target == k)) ≤ volume n.id rs := by
    clear zero
    induction rs with
    | nil => exact Nat.le_refl _
    | cons r rs ih => cases h : r.target == k <;> simp [List.filter,h,volume] <;> omega
  unfold Balanced
  rw [zero]
  split <;> omega

variable {seen : Moment} {s : Stage P}

theorem extend {rs rows : List (Record String P)} {ms out : List Match}
    (distinct : s.notice.active.target ≠ s.notice.passive.target)
    (id : s.notice.id = n.id → s.notice = n)
    (h : Trace seen s rs ms rows out) (start : Balanced n k rs) : Balanced n k rows := by
  induction h with
  | start => exact start
  | add _ m _ _ _ _ _ ih =>
    obtain ⟨left,right⟩ := equalExtinction m
    unfold Balanced at ih ⊢
    by_cases same : s.notice.id = n.id
    · have eq := id same
      subst n
      by_cases a : s.notice.active.target = k
      · have b : s.notice.passive.target ≠ k := fun e => distinct (a.trans e.symm)
        simp [List.filter,volume,a,(beq_eq_false_iff_ne _ _).mpr b,left,right] at ih ⊢
        omega
      by_cases b : s.notice.passive.target = k
      · simp [List.filter,volume,b,(beq_eq_false_iff_ne _ _).mpr a,left,right] at ih ⊢
        omega
      simp [List.filter,volume,a,b,(beq_eq_false_iff_ne _ _).mpr a,
        (beq_eq_false_iff_ne _ _).mpr b] at ih ⊢
      exact ih
    cases a : s.notice.active.target == k <;> cases b : s.notice.passive.target == k <;>
      simpa [List.filter,a,b,volume,same] using ih

theorem chain {base : Book String P} (xs : List (Stage P)) (w z : Working base seen)
    (good : BatchStages.Good xs)
    (id : ∀ s ∈ xs, s.notice.id = n.id → s.notice = n)
    (start : Balanced n k w.book.records) (run : PostedInSequence seen xs w z) :
    Balanced n k z.book.records := by
  induction xs generalizing w with
  | nil => cases run; exact start
  | cons s xs ih =>
    obtain ⟨next,h,_,tail⟩ := run
    exact ih next (fun t m => good t (.tail _ m)) (fun t m => id t (.tail _ m))
      (extend n k (good s (.head _)).1 (id s (.head _)) (post seen s w next h) start) tail

variable (b : Book String P) (ns : List (Notice P)) (cut : Moment) (l : Result P)
variable (run : evaluate b ns cut = .ok l) (listed : n ∈ ns)

theorem target :
    postedTo l n.id k = if n.active.target = k ∨ n.passive.target = k then l.applied n.id else 0 := by
  have mem := List.mem_map_of_mem Notice.id ((PublicActRegister.erase_members ..).mpr listed)
  obtain ⟨xs,plan,_,_,last,h,result⟩ := evaluate_replays b ns cut l run
  have good := BatchStages.ordered cut b ns xs plan
  have identity : ∀ t ∈ byDecision xs, t.notice.id = n.id → t.notice = n := by
    intro t m
    exact BatchIdentity.unique b ns cut xs plan n t.notice listed
      (SetoffStages.ordered cut ns b xs plan t m).1
  let src : Result P := ⟨cut,sourceBook b (ns.eraseDups.map (·.id)),[]⟩
  have zero : volume n.id src.book.records = 0 := public_volume b ns src .initial n.id mem
  have eq : Balanced n k l.book.records := by
    rw [← result]
    apply chain n k _ _ last good identity _ h
    exact initial n k src.book.records zero
  unfold Balanced at eq
  rw [public_volume b ns l (evaluate_paired _ _ _ _ run) n.id mem] at eq
  unfold postedTo
  split <;> rename_i cond <;> simp only [cond,if_true,if_false] at eq <;> omega

end Obligations.Audit.BatchAccounts
