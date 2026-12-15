import Audit.BookForfeitReview
namespace Obligations.Audit.BookForfeit
open Penalty CurrencyClause
variable {K P : Type}

def residual (a : Accrued) (c : Option Contribution404) (r : Nat) :=
  match c with
  | none => r = a.amount
  | some x => x.established = true ∧ x.remainingByCourt ≤ a.amount ∧ r = x.remainingByCourt

def permits (r limit : Nat) (rev : Review) (unit : MinimumUnitReading) (n : Nat) :=
  if r = 0 then n = 0 else
    match rev with
    | .classifyIncrease => False
    | .noGround => n = r
    | .mayReduce =>
      (0 < n ∧ n < r ∧ limit ≤ n) ∨
      (n = r ∧ (r ≤ limit ∨ (r = 1 ∧ unit = .keepMinimum)))

theorem cut (a : Accrued) (c : Option Contribution404) (r : Nat) (h : residual a c r)
    (f : Findings) (award : Option Nat) (limit : Nat) (u : MinimumUnitReading) :
    decideAmount a c f award limit u =
      (decideAmount ⟨a.origin,r⟩ none f award limit u).map
        (fun d => {d with accrued := a.amount}) := by
  cases c
  all_goals simp only [residual] at h
  all_goals first | subst r | obtain ⟨e,b,rfl⟩ := h
  all_goals
    simp_all only [decideAmount,bind,Except.bind,pure,Except.pure,
      Bool.not_true, Bool.false_eq_true, if_false,Nat.not_lt_of_ge]
    repeat' split
    all_goals first | rfl | simp_all [Except.map]

theorem single (o : Origin) (r : Nat) (f : Findings) (limit : Nat)
    (u : MinimumUnitReading) (n : Nat) :
    decideAmount ⟨o,r⟩ none f (some n) limit u = .ok ⟨r,r,n⟩ ↔
      permits r limit (f.review o) u n := by
  by_cases zero : r = 0
  · subst r
    cases n <;> simp [decideAmount,permits,Option.any,bind,Except.bind,pure,Except.pure]
  cases e : f.review o with
  | classifyIncrease => simp [decideAmount,permits,e,zero,bind,Except.bind,pure,Except.pure]
  | noGround =>
    by_cases q : n = r <;>
      simp [decideAmount,permits,e,zero,q,Option.any,bind,Except.bind,pure,Except.pure]
  | mayReduce =>
    by_cases m : r = 1 ∧ limit = 0
    · obtain ⟨rfl,rfl⟩ := m
      cases u <;> by_cases q : n = 1 <;>
        simp [decideAmount,permits,e,q,Option.any,bind,Except.bind,pure,Except.pure] <;> omega
    simp [decideAmount,permits,e,zero,m,bind,Except.bind,pure,Except.pure]
    split <;> simp_all <;> omega

end Obligations.Audit.BookForfeit
