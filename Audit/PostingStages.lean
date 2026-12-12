import Audit.NoticeGrid

namespace Obligations.Audit.PostingGrid
open ClaimTransfer NoticeScenarios NoticeGrid
open Surety (Moment)
variable {K P I : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]
variable (ts : List Moment) {xs ys : List (Notice K P)}

private def Stable (s : ChainState K P n) (e : Except Issue (ChainState K P n)) :=
  ∀ last, e = .ok last → last.stages = s.stages

private theorem seq {A : Type} (s : ChainState K P n) (a : Except Issue A)
    (f : A → Except Issue (ChainState K P n)) :
    Stable s (a >>= f) ↔ ∀ x, a = .ok x → Stable s (f x) := by
  cases a with
  | error _ => simp [Stable,bind,Except.bind]
  | ok x => simp [bind,Except.bind]
private theorem cond (s : ChainState K P n) (p : Prop) [Decidable p]
    (x y : Except Issue (ChainState K P n)) :
    Stable s (if p then x else y) ↔ (p → Stable s x) ∧ (¬p → Stable s y) := by
  split <;> simp_all
private theorem final (s v : ChainState K P n) :
    Stable s (pure v) ↔ v.stages = s.stages := by
  simp [Stable,pure,Except.pure]
private theorem fail (s : ChainState K P n) (e : Issue) :
    Stable s (throw e) := by
  simp [Stable,throw,MonadExceptOf.throw]

private theorem skipErr {A B : Type} (e : Issue) (f : A → Except Issue B) :
    (throw e >>= f) = throw e := rfl
private theorem ret {A B : Type} (x : A) (f : A → Except Issue B) :
    (pure x >>= f) = f x := rfl

set_option maxHeartbeats 2000000 in
theorem posted (c : Series K P I) (s last : ChainState K P c.base.claim.quantity)
    (row : Entry K (Posting K P I)) (ok : c.post s row = .ok last) :
    last.stages = s.stages := by
  suffices Stable s (c.post s row) from this last ok
  clear ok
  obtain ⟨key,id,t,event⟩ := row
  cases event <;> simp only [Series.post,skipErr,ret]
  all_goals simp only [seq,cond,final,fail,implies_true,and_true,true_and,forall_const]
  all_goals repeat' first | split | simp only [seq,cond,final,fail,implies_true,and_true,true_and,forall_const] | (intro) | constructor | trivial
end Obligations.Audit.PostingGrid
