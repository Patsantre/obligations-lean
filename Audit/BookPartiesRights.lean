import Audit.BookPartiesRespondent
namespace Obligations.Audit.BookParties

open Consistency Composition

/- Сарбаш, гл. 1 § 3, с. 24–29. Каждый индекс обозначает элементарную
обязанность в рамках одной связи. Для встречных предоставлений индексы разные. -/
inductive Basis where
  | statute | otherAct | agreement
  deriving DecidableEq

structure Relation (P A I : Type) where
  duty : I → Obligation P A
  first : I
  distinct : ∀ i, (duty i).debtor ≠ (duty i).creditor
  mentioned : P → Prop
  grant : Basis → P → I → Prop

variable {P A I : Type} (r : Relation P A I)

def party (p : P) := ∃ i, (r.duty i).debtor = p ∨ (r.duty i).creditor = p

def entitled (p : P) (i : I) := p = (r.duty i).creditor ∨
  (¬ party r p ∧ ∃ basis, r.grant basis p i)

structure Query (P A : Type) where
  claimant : P
  respondent : P
  content : Content A

def right (q : Query P A) := ∃ i, entitled r q.claimant i ∧
  q.respondent = (r.duty i).debtor ∧ q.content = (r.duty i).content

theorem two_roles : ∃ d c, d ≠ c ∧ party r d ∧ party r c ∧
    right r ⟨c,d,(r.duty r.first).content⟩ :=
  ⟨_,_,r.distinct r.first,⟨r.first,.inl rfl⟩,⟨r.first,.inr rfl⟩,r.first,.inl rfl,rfl,rfl⟩

theorem third_never_owes (q : Query P A) (outside : ¬ party r q.respondent) : ¬ right r q := by
  rintro ⟨i,_,e,_⟩
  exact outside ⟨i,.inl e.symm⟩

theorem third_exact (q : Query P A) (outside : ¬ party r q.claimant) :
    right r q ↔ ∃ i b, r.grant b q.claimant i ∧ q.respondent = (r.duty i).debtor ∧
      q.content = (r.duty i).content := by
  constructor
  · rintro ⟨i,(e|⟨_,b,h⟩),rest⟩
    · exact False.elim (outside ⟨i,.inr e.symm⟩)
    exact ⟨i,b,h,rest⟩
  rintro ⟨i,b,h,rest⟩
  exact ⟨i,.inr ⟨outside,b,h⟩,rest⟩

theorem naming_irrelevant (names : P → Prop) (q : Query P A) :
    right {r with mentioned := names} q ↔ right r q := Iff.rfl

theorem ordinary_exact (q : Query P A) (inside : party r q.claimant) :
    right r q ↔ ∃ i, (r.duty i).MatchesClaim q.claimant q.respondent q.content := by
  constructor
  · rintro ⟨i,h,rest⟩
    exact ⟨i,h.resolve_right (fun k => k.1 inside),rest⟩
  rintro ⟨i,h,rest⟩
  exact ⟨i,.inl h,rest⟩

inductive Rule where
  | direct | benefit | outsideDebtor | noBasis

def model (P A I : Type) :
    Model (Relation P A I) Unit Rule (Query P A) Bool (Query P A → Prop) where
  admissible a := a.knownThrough.before a.cut = false
  possible a out := ∀ q, out q ↔ right a.history q
  derives a rule q f :=
    let h := a.history
    match rule with
    | .direct => f = true ∧ ∃ i, (h.duty i).MatchesClaim q.claimant q.respondent q.content
    | .benefit => f = true ∧ ¬ party h q.claimant ∧ ∃ i b, h.grant b q.claimant i ∧
        q.respondent = (h.duty i).debtor ∧ q.content = (h.duty i).content
    | .outsideDebtor => f = false ∧ ¬ party h q.respondent
    | .noBasis => f = false ∧ ¬ party h q.claimant ∧ ∀ i b, ¬ h.grant b q.claimant i
  satisfies out q f := f = true ↔ out q
  gap _ _ := False

theorem joint : JointlyRealizable (model P A I) := by
  intro a _
  refine ⟨right a.history,fun _ => Iff.rfl,?_⟩
  intro rule q f h
  change f = true ↔ right a.history q
  cases rule with
  | direct =>
    obtain ⟨rfl,i,e,rest⟩ := h
    exact iff_of_true rfl ⟨i,.inl e,rest⟩
  | benefit =>
    obtain ⟨rfl,no,g⟩ := h
    exact iff_of_true rfl ((third_exact _ _ no).mpr g)
  | outsideDebtor =>
    obtain ⟨rfl,no⟩ := h
    exact iff_of_false (by decide) (third_never_owes _ _ no)
  | noBasis =>
    obtain ⟨rfl,no,none⟩ := h
    refine iff_of_false (by decide) ?_
    intro yes
    obtain ⟨i,b,e,_⟩ := (third_exact _ _ no).mp yes
    exact none i b e

end Obligations.Audit.BookParties
