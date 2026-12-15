import Audit.BookOrderMixedStageTrace
import Audit.PostingPlan
import Audit.SetoffStages
import Obligations.AssignedSetoff
namespace Obligations.Audit.BookSetoffProof
open AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open BookFill.Sales.Timed.OrderAudit.Timeline.Mixed.Proceedings
variable {P : Type} [DecidableEq P]

def permission (n : Setoff.Notice P) (holder : P) (asOf : Moment) : Option Bool :=
  let parties := n.declarant == n.active.target.creditor && n.active.target.debtor == n.passive.target.creditor &&
    n.declarant == n.passive.target.debtor && n.recipient == holder && n.declarant != n.recipient
  let clear := n.prohibitions.map fun ban => match ban with
    | .statute _ e | .contract _ e => (e.atTime asOf).map (!·)
  Delay.together ([some parties,some (n.active.subject == n.passive.subject),
    some (n.active.protection == .ordinary && n.passive.protection == .ordinary),
    (n.active.limitationExpired.atTime asOf).map (!·),n.deliveryProved.atTime asOf,n.validDeclaration.atTime asOf] ++ clear)

theorem clear (n : Setoff.Notice P) (holder : P) (cut : Moment)
    (h : permission n holder cut = some true) :
    n.active.limitationExpired.atTime cut = some false ∧
    n.deliveryProved.atTime cut = some true ∧ n.validDeclaration.atTime cut = some true := by
  have each (xs : List (Option Bool)) (ok : Delay.together xs = some true)
      (v : Option Bool) (m : v ∈ xs) : v = some true := by
    unfold Delay.together at ok
    split at ok
    · contradiction
    split at ok
    · contradiction
    cases v with
    | none => contradiction
    | some b => cases b <;> first | contradiction | rfl
  unfold permission at h
  have act := each _ h _ (.tail _ (.tail _ (.tail _ (.head _))))
  refine ⟨?_,each _ h _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
    each _ h _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))⟩
  cases e : n.active.limitationExpired.atTime cut <;> simp [e] at act ⊢
  exact act

open Setoff (Stage Working)
def screenedAt (p : Option Bool) (xs : List (Stage P)) :=
  ∀ s ∈ xs, s.permitted = p

theorem loop {A : Type} (p : Option Bool) (f : A → List (Stage P) →
    Except (Damages.Issue String) (ForInStep (List (Stage P)))) (xs : List A) (ys : List (Stage P))
    (start : screenedAt p ys)
    (step : ∀ a acc, screenedAt p acc → ∃ next, f a acc = .ok (.yield next) ∧ screenedAt p next) :
    Safe (screenedAt p) (List.forIn.loop f xs ys) := by
  induction xs generalizing ys with
  | nil => exact (done ..).mpr start
  | cons a xs ih =>
    obtain ⟨next,h,ok⟩ := step a ys start
    rw [List.forIn.loop,h]
    exact ih next ok

theorem no_permission (n : Setoff.Notice P) (holder : P) (cut : Moment)
    (b : Discharge.Book String P) (bad : permission n holder cut ≠ some true) :
    Safe (screenedAt none) (n.stages b cut holder) := by
  have empty : screenedAt (P := P) none [] := by simp [screenedAt]
  unfold Setoff.Notice.stages
  cases n.delivered <;> simp only [seq,branch,done,empty,implies_true,true_and]
  rename_i delivered
  intro check
  change ¬(cut.before delivered || n.limit == some 0 || permission n holder cut == some false) = true at check
  have missing : permission n holder cut = none := by
    cases h : permission n holder cut with
    | none => rfl
    | some v => cases v <;> simp [h] at check bad
  intros
  rename_i out h
  apply loop none _ _ [] empty _ out h
  intro t acc ok
  cases ht : cut.before t <;> simp only [ht,Bool.false_eq_true,if_false,if_true]
  · split
    · refine ⟨_,rfl,?_⟩
      intro s m
      rcases List.mem_cons.mp m with rfl | mem
      · exact missing
      exact ok _ mem
    exact ⟨_,rfl,ok⟩
  exact ⟨_,rfl,ok⟩
end Obligations.Audit.BookSetoffProof
