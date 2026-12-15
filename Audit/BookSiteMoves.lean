import Audit.BookSiteInitial
namespace Obligations.Audit.BookSite
open Consistency Composition

open PlaceOfPerformance
variable {P A L : Type}

open PerformanceCosts

structure Move (L : Type) where
  old : L
  change : Change old
  notice : Option Nat
  extra : Nat

def chain (p : L) (start : Nat) : List (Move L) → Prop
  | [] => True
  | m::ms => m.old = p ∧ start ≤ m.change.effectiveDay ∧
      chain m.change.destination (m.change.effectiveDay+1) ms

def location (p : L) (day : Nat) : List (Move L) → L
  | [] => p
  | m::ms => if m.change.effectiveDay ≤ day then location m.change.destination day ms else p

def charge (role : Role) (day : Nat) : List (Move L) → Nat
  | [] => 0
  | m::ms => (if m.change.effectiveDay ≤ day ∧ m.change.causedBy = role then m.extra else 0)
      + charge role day ms

def total (day : Nat) : List (Move L) → Nat
  | [] => 0
  | m::ms => (if m.change.effectiveDay ≤ day then m.extra else 0) + total day ms

variable (p : L) (day : Nat) (ms : List (Move L))

theorem costs : charge .debtor day ms + charge .creditor day ms = total day ms := by
  induction ms with
  | nil => rfl
  | cons m xs ih =>
    cases h : m.change.causedBy <;> simp [charge,total,h] <;> omega

theorem before (start : Nat) (ordered : chain p start ms) (h : day < start) :
    location p day ms = p ∧ total day ms = 0 := by
  induction ms generalizing p start with
  | nil => exact ⟨rfl,rfl⟩
  | cons m xs ih =>
    obtain ⟨_,le,next⟩ := ordered
    have lt := Nat.lt_of_lt_of_le h le
    have later := ih _ _ next (by omega)
    simp [location,total,Nat.not_le_of_lt lt,later.2]

theorem single (m : Move L) : location m.old day [m] = m.change.placeOn day := by
  simp [location,Change.placeOn]

theorem step (start : Nat) (m : Move L) (ordered : chain p start (m::ms)) :
    location p m.change.effectiveDay (m::ms) = m.change.destination ∧
    total m.change.effectiveDay (m::ms) = m.extra := by
  have next := before _ _ _ _ ordered.2.2 (Nat.lt_succ_self _)
  simp [location,total,next.1,next.2]

def renotify (f : Move L → Option Nat) (ms : List (Move L)) :=
  ms.map fun m => {m with notice := f m}

theorem notice_invariant (f : Move L → Option Nat) (who : Role) :
    location p day (renotify f ms) = location p day ms ∧
    charge who day (renotify f ms) = charge who day ms ∧
    (∀ start, chain p start (renotify f ms) ↔ chain p start ms) := by
  induction ms generalizing p with
  | nil => simp [renotify,location,charge,chain]
  | cons m xs ih =>
    obtain ⟨place,cost,seq⟩ := ih m.change.destination
    rw [show renotify f (m::xs) = {m with notice := f m} :: renotify f xs from rfl]
    simp [location,charge,chain,place,cost,seq]

theorem allocation (d : Obligation P A) (m : Move L) :
    m.change.additionalCostBearer d = m.change.additionalRiskBearer d ∧
    (m.change.causedBy = .creditor → m.change.additionalRiskBearer d = d.creditor) ∧
    (m.change.causedBy = .debtor → m.change.additionalRiskBearer d = d.debtor) := by
  exact ⟨sameBearerForConsequencesOfChange m.change d,
    fun h => by simp [Change.additionalRiskBearer,h],fun h => by simp [Change.additionalRiskBearer,h]⟩

end Obligations.Audit.BookSite
