import Audit.BookBondDemand
namespace Obligations.Audit.BookBond
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookParties Confusion
open Surety (Moment)
variable {P : Type}

variable [DecidableEq P] (b : Bond P) (cut : Moment) (o : BondPosition P)

def serves (o : BondPosition P) (k : Route) (q : Query P Nat) :=
  ∃ x, duty o k = some x ∧ x.MatchesClaim q.claimant q.respondent q.content

theorem serves_surety (h : position b cut o) (q : Query P Nat) :
    serves o .security q ↔
      o.owner ≠ provider b ∧ o.owner ≠ issuer b ∧ 0 < o.coveredDue ∧
      q.claimant = o.owner ∧ q.respondent = provider b ∧ q.content = .perform o.coveredDue := by
  constructor
  · rintro ⟨x,m,e⟩
    obtain ⟨ne,away,pos,rfl⟩ := (security _ _ _ h _).mp m
    exact ⟨ne,away,pos,e⟩
  rintro ⟨ne,away,pos,e⟩
  exact ⟨_,(security _ _ _ h _).mpr ⟨ne,away,pos,rfl⟩,e⟩

theorem serves_issuer (h : position b cut o) (q : Query P Nat) :
    serves o .issuer q ↔ o.owner ≠ issuer b ∧ b.principal.dueDay < cut.day ∧
      0 < o.principalBalance ∧ q.claimant = o.owner ∧ q.respondent = issuer b ∧
      q.content = .perform o.principalBalance := by
  constructor
  · rintro ⟨x,m,e⟩
    obtain ⟨ne,due,pos,rfl⟩ := (primary _ _ _ h _).mp m
    exact ⟨ne,due,pos,e⟩
  rintro ⟨ne,due,pos,e⟩
  exact ⟨_,(primary _ _ _ h _).mpr ⟨ne,due,pos,rfl⟩,e⟩

theorem empty_iff (h : position b cut o) :
    ¬ Nonempty (Present o) ↔ o.owner = issuer b ∨
      ((cut.day ≤ b.principal.dueDay ∨ o.principalBalance = 0) ∧
        (o.owner = provider b ∨ o.coveredDue = 0)) := by
  constructor
  · intro none
    by_cases e : o.owner = issuer b
    · exact .inl e
    right
    constructor
    · by_cases due : b.principal.dueDay < cut.day
      · right
        apply Classical.byContradiction
        intro pos
        exact none ⟨⟨(.issuer,_),(primary _ _ _ h _).mpr ⟨e,due,Nat.pos_of_ne_zero pos,rfl⟩⟩⟩
      exact .inl (by omega)
    by_cases ne : o.owner = provider b
    · exact .inl ne
    right
    apply Classical.byContradiction
    intro pos
    exact none ⟨⟨(.security,_),(security _ _ _ h _).mpr ⟨ne,e,Nat.pos_of_ne_zero pos,rfl⟩⟩⟩
  rintro fail ⟨⟨⟨k,x⟩,m⟩⟩
  cases k with
  | issuer =>
    obtain ⟨e,due,pos,_⟩ := (primary _ _ _ h _).mp m
    have bad := (fail.resolve_left e).1
    omega
  | security =>
    obtain ⟨ne,e,pos,_⟩ := (security _ _ _ h _).mp m
    have bad := (fail.resolve_left e).2.resolve_left ne
    omega

theorem continuing (h : position b cut o) (held : o.owner = provider b)
    (notIssuer : provider b ≠ issuer b) (due : b.principal.dueDay < cut.day)
    (pos : 0 < o.principalBalance) (later : Moment) (other : BondPosition P)
    (after : cut.before later = true) (next : position b later other) :
    o.againstSurety = none ∧
    serves o .issuer ⟨provider b,issuer b,.perform o.principalBalance⟩ ∧
    (∀ q, serves other .security q ↔ other.owner ≠ provider b ∧ other.owner ≠ issuer b ∧
      0 < other.coveredDue ∧ q.claimant = other.owner ∧ q.respondent = provider b ∧
      q.content = .perform other.coveredDue) ∧
    cut ≠ later := by
  refine ⟨by rw [h.2,if_pos (.inl held)],(serves_issuer _ _ _ h _).mpr
    ⟨by rwa [held],due,pos,held.symm,rfl,rfl⟩,serves_surety _ _ _ next,?_⟩
  rintro rfl
  simp [Moment.before] at after

end Obligations.Audit.BookBond
