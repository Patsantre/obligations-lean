import Audit.BookForfeitForm
namespace Obligations.Audit.BookForfeit
open Penalty CurrencyClause
variable {K P : Type}

open Security
variable [DecidableEq K]

def dominates (a b : Tariff) := ∀ n, a.scaledAt n ≤ b.scaledAt n

def crosses (a b : Tariff) :=
  (∃ n, a.scaledAt n < b.scaledAt n) ∧ (∃ n, b.scaledAt n < a.scaledAt n)

theorem reversed (a b : Tariff) :
    ¬ a.boundedBy b = true ↔ ∃ n, b.scaledAt n < a.scaledAt n := by
  rw [all_bases]
  constructor
  · intro h
    apply Classical.byContradiction
    exact fun k => h (fun n => Nat.le_of_not_lt (fun e => k ⟨n,e⟩))
  rintro ⟨n,e⟩ h
  exact Nat.not_lt_of_ge (h n) e

theorem floor (id : K) (basis : Basis) (l : Statutory) (c : Option (Clause K))
    (out : Option Selected) (ok : select id basis (some l) c = .ok out) :
    out = some ⟨.statute,l.tariff⟩ ∨
    ∃ t, out = some ⟨.increasedStatute,t⟩ ∧ l.increaseAllowed = true ∧
      dominates l.tariff t ∧ ∃ x, l.tariff.scaledAt x < t.scaledAt x := by
  unfold select at ok
  cases e : c.bind (fun a => if a.instrument.recognizes id basis then some a.tariff else none) with
  | none =>
    rw [e] at ok
    exact Or.inl (Except.ok.inj ok).symm
  | some t =>
    rw [e] at ok
    simp only [pure,Except.pure] at ok
    split at ok
    next => exact Or.inl (Except.ok.inj ok).symm
    next no =>
      split at ok
      next y =>
        simp at no
        exact Or.inr ⟨t,(Except.ok.inj ok).symm,no.1,(all_bases _ _).mp y,
          (reversed _ _).mp (by simp [no.2])⟩
      next => contradiction

theorem conflict (id : K) (basis : Basis) (l : Statutory) (c : Clause K) :
    select id basis (some l) (some c) = .error .incomparableTariffs ↔
      c.instrument.recognizes id basis = true ∧ l.increaseAllowed = true ∧
      crosses l.tariff c.tariff := by
  unfold crosses
  rw [← reversed,← reversed]
  cases h : c.instrument.recognizes id basis <;> cases a : l.increaseAllowed <;>
    cases e : c.tariff.boundedBy l.tariff <;> cases f : l.tariff.boundedBy c.tariff <;>
    simp [select,Option.bind,h,a,e,f,pure,Except.pure,throw,Except.bind,bind]
  rfl

end Obligations.Audit.BookForfeit
