import Obligations.Damages

namespace Obligations.Audit.DamageBoundRestriction
open Damages Surety

/-- Если мера уже определила сумму для больших потерь, то вопрос об умысле
не может помешать расчёту для меньшей суммы на ту же дату. -/
theorem legacy (l : Limit) (known : Moment) {x y z : Nat} (smaller : y ≤ x)
    (ok : l.apply (Key := K) x known = .ok z) :
    l.apply (Key := K) y known = .ok (min y z) := by
  cases l with
  | full => simp [Limit.apply,pure,Except.pure] at ok ⊢; omega
  | byLaw cap => simp [Limit.apply,pure,Except.pure] at ok ⊢; omega
  | inAdvance cap intent =>
    by_cases small : x ≤ cap
    · have low := Nat.le_trans smaller small
      simp [Limit.apply,small,low,pure,Except.pure] at ok ⊢
      omega
    · cases observed : intent.atTime known with
      | none => simp [Limit.apply,small,observed,throw,MonadExceptOf.throw] at ok
      | some b =>
        cases b <;> by_cases low : y ≤ cap <;>
          simp [Limit.apply,small,low,observed,bind,Except.bind,pure,Except.pure] at ok ⊢ <;> omega

theorem terms (t : LimitTerms K P) (l : Limit) (cut known : Moment)
    {x y z : Nat} (smaller : y ≤ x) (ok : t.bound l x cut known = .ok z) :
    t.bound l y cut known = .ok (min y z) := by
  let stat (n : Nat) := (t.statute.bind (·.ceiling)).elim n (min n)
  have reduced : stat y = min y (stat x) := by
    dsimp only [stat]
    cases t.statute.bind (·.ceiling) <;> simp [Option.elim] <;> omega
  have below (n w : Nat) (ok' : l.apply (Key := K) n known = .ok w) : w ≤ n := by
    have same := legacy l known (Nat.le_refl n) ok'
    rw [ok'] at same
    have := Except.ok.inj same
    omega
  have shrink (n w : Nat) (ok' : l.apply (Key := K) n known = .ok w) :
      l.apply (Key := K) (min y n) known = .ok (min y w) := by
    have h := legacy l known (Nat.min_le_right y n) ok'
    have hw := below n w ok'
    simpa [show min (min y n) w = min y w by omega] using h
  unfold LimitTerms.bound at ok ⊢
  dsimp only at ok ⊢
  generalize hs : (t.statute.bind (·.ceiling)).elim x (min x) = sx at ok
  generalize ht : (t.statute.bind (·.ceiling)).elim y (min y) = sy
  change stat x = sx at hs
  change stat y = sy at ht
  rw [hs,ht] at reduced
  cases clause : t.clause with
  | none => simpa [clause,reduced] using shrink _ _ (by simpa [clause] using ok)
  | some c =>
    simp only [clause] at ok ⊢
    generalize t.clauseStatus cut known _ = status at ok ⊢
    cases status <;> dsimp only at ok ⊢
    all_goals first | exact reduced ▸ shrink _ _ ok | skip
    case applies =>
      rw [reduced,show min (min y sx) c.cap = min y (min sx c.cap) by omega]
      exact shrink _ _ ok
    case unresolved issue =>
      cases h : l.apply (Key := K) sx known with
      | error e => simp [h,bind,Except.bind] at ok
      | ok w =>
        simp only [h,bind,Except.bind] at ok
        split at ok
        next within =>
          cases ok
          rw [reduced,shrink _ _ h]
          simp [bind,Except.bind,show min y z ≤ c.cap by omega,pure,Except.pure]
        next => contradiction

theorem file [DecidableEq K] [DecidableEq P] (f : File K P) (cut known : Moment)
    {x y z : Nat} (smaller : y ≤ x) (ok : f.boundedDamages x cut known = .ok z) :
    f.boundedDamages y cut known = .ok (min y z) := by
  unfold File.boundedDamages at ok ⊢
  cases h : f.limitTerms with
  | none => exact (by simpa [h] using legacy f.limit known smaller (by simpa [h] using ok))
  | some t =>
    simp only [h] at ok ⊢
    split at ok <;> rename_i eq
    · contradiction
    · simpa [eq] using terms t f.limit cut known smaller ok

end Obligations.Audit.DamageBoundRestriction
