import Audit.RedressPostings
import Audit.GuaranteeResponseConsistency

namespace Obligations.Audit.RedressAward
open IndependentGuarantee Variation GuarantorLiability GuaranteeResponse
open RedressRecords RedressPostings Consistency Composition
open ReturnCapacity (sum)
variable {K P : Type} [DecidableEq K] [DecidableEq P]
abbrev Duty (K P : Type) := Option (Obligation P (Transfer K))
def quantity (d : Duty K P) : Nat :=
  match d with | some ⟨_,_,.perform a⟩ => a.quantity | _ => 0

variable (f : File K P) (p : Proceedings K P) (e : Evidence K P) (t : Moment)
    (s : State K P) (perf : Duty K P) (i n d above other : Nat) (lim : LiabilityLimit)
    (a : Award K P)

def room (spent : Nat) : Option Nat :=
  let allocated := spent + e.reservedForOthers.getD 0
  match lim with
  | .additional cap => some (cap - allocated)
  | .includingPrincipal cap =>
    some (cap - ((f.principalPaid t).toOption.getD 0 + quantity perf + allocated))
  | _ => none

structure Booked (xs : List (Row K P)) (spent : Nat) : Prop where
  rows : e.posted s.initial t = .ok xs
  credited : a.satisfied = sum (here s p.demand t) xs
  allocation : spent + a.satisfied = sum (included p.demand lim) xs
  facts : a.performance = perf ∧ a.interest = i ∧ a.penalty = n ∧
    a.sameDelayLoss = d ∧ a.otherLoss = other
  charge : applyLimit (i+n+above+other) (room f e t perf lim spent) e.conduct = .ok a.grossLiability
  duty : a.additional = Money.paymentDuty s.initial.guarantor (s.holderAt t)
    (Transfer.mk (.money e.cash)) (a.grossLiability - a.satisfied)

theorem booked (h : settle f p e t s perf i n d above other lim = .ok a) :
    ∃ xs spent, Booked f p e t s perf i n d above other lim a xs spent := by
  unfold settle at h
  replace h := passed h
  rcases h with ⟨xs,rows,h⟩
  replace h := passed h
  rcases h with ⟨⟨spent,got⟩,run,h⟩
  have bal := totals s p.demand t lim xs 0 0 ⟨spent,got⟩ run
  simp only [Nat.zero_add] at bal
  refine ⟨xs,spent,?_⟩
  clear run
  cases lim <;> dsimp only at h
  all_goals
    try simp only [if_true,if_false,show ∀ m, LiabilityLimit.additional m ≠ .includingPrincipal m from
      fun _ e => nomatch e] at h
  all_goals
    repeat' first
      | (change Except.ok _ = _ at h; cases h)
      | (change Except.error _ = _ at h; cases h)
      | (replace h := passed h; rcases h with ⟨_,_,h⟩)
      | split at h
  all_goals
    refine ⟨rows,bal.1,bal.2,⟨rfl,rfl,rfl,rfl,rfl⟩,?_,rfl⟩
    try assumption
  · rfl
  · rename_i paid paidOk _ _ _ calculated
    cases q : f.principalPaid t with
    | error err => rw [q] at paidOk; contradiction
    | ok m =>
      rw [q] at paidOk
      change Except.ok m = _ at paidOk
      cases paidOk
      simp only [room,q,Except.toOption,Option.getD]
      exact calculated

private theorem guardOk {α : Type} {q : Prop} [Decidable q] {err : RedressRecords.Error}
    {y : Except RedressRecords.Error α} {out : α}
    (h : (if q then Except.error err else y) = .ok out) : ¬q ∧ y = .ok out := by
  split at h
  · contradiction
  · exact ⟨by assumption,h⟩

private theorem branch {α : Type} {q : Prop} [Decidable q] {x y z : α}
    (h : (if q then x else y) = z) : (q ∧ x = z) ∨ (¬q ∧ y = z) := by
  split at h
  · exact .inl ⟨by assumption,h⟩
  · exact .inr ⟨by assumption,h⟩

set_option maxHeartbeats 1500000 in
theorem extract (rates : Interest)
    (money : ∀ s, f.stateAt t = .ok s → ∃ c, s.initial.subject = .money c) (h : assess f p e rates t = .ok a) :
    ∃ state, f.stateAt t = .ok state ∧ state.initial.id = e.guarantee ∧
      e.guarantee = p.guarantee ∧ e.demand = p.demand ∧
      (∀ c, state.initial.subject = .money c → e.cash = c) ∧
      ∃ performance interest sanction delay extra loss limit,
        (e.penalty = none → sanction = 0 ∧ extra = excessLoss interest delay) ∧
        (e.penalty ≠ none → interest = 0) ∧
        settle f p e t state performance interest sanction delay extra loss limit = .ok a := by
  unfold assess at h
  replace h := passed h
  rcases h with ⟨state,ok,h⟩
  have st : f.stateAt t = .ok state := by
    cases eq : f.stateAt t with
    | error err => rw [eq] at ok; contradiction
    | ok v =>
      rw [eq] at ok
      change Except.ok v = _ at ok
      cases ok
      rfl
  replace h := guardOk h; rcases h with ⟨same,h⟩
  simp at same
  refine ⟨state,st,same.2,same.1.1,same.1.2,?_,?_⟩
  · intro c eq
    replace h := passed h; rcases h with ⟨_,_,h⟩
    replace h := passed h; rcases h with ⟨_,_,h⟩
    rw [eq] at h
    by_cases ne : e.cash = c
    · exact ne
    replace h := guardOk h; simp [ne] at h
  · replace h := passed h; rcases h with ⟨_,_,h⟩
    replace h := passed h; rcases h with ⟨_,_,h⟩
    obtain ⟨currency,subj⟩ := money state st
    rw [subj] at h
    all_goals
      try (replace h := guardOk h; rcases h with ⟨_,h⟩)
      replace h := passed h; rcases h with ⟨_,_,h⟩
      replace h := branch h
      rcases h with (⟨cond,h⟩|⟨cond,h⟩)
    all_goals
      replace h := passed h; rcases h with ⟨⟨interest,start⟩,rate,h⟩
      replace h := passed h; rcases h with ⟨_,_,h⟩
      replace h := passed h; rcases h with ⟨⟨delay,first,otherLoss⟩,_,h⟩
      rename_i run
      clear run
      dsimp only at h
      cases ep : e.penalty <;> rw [ep] at h
    all_goals
      try (replace h := guardOk h; rcases h with ⟨displaced,h⟩)
      repeat' first
        | (refine ⟨_,_,_,_,_,_,_,?_,?_,h⟩ <;> clear h)
        | (replace h := guardOk h; rcases h with ⟨_,h⟩)
        | (replace h := passed h; rcases h with ⟨_,_,h⟩)
        | (replace h := branch h; rcases h with (⟨_,h⟩|⟨_,h⟩))
    all_goals simp
    all_goals
      first
      | (change Except.ok _ = _ at rate; cases rate; rfl)
      | (simp [ep] at cond; simp [cond] at displaced)

end Obligations.Audit.RedressAward
