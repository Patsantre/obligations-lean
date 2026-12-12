import Audit.AllocationGroups

namespace Obligations.Audit.AllocationScoped
open Consistency Composition AllocationSearch AllocationUses AllocationGroups
variable {I H R : Type} [DecidableEq I]
variable (gs : List (Group I)) (base : Bounds I) (a : Assessment H R)
variable (g : Group I)

def restrict (b : Bounds I) : Bounds I :=
  ⟨fun i => if i ∈ g.1 then b.low i else base.low i,
   fun i => if i ∈ g.1 then b.high i else base.high i⟩

def localize (u : Use I H R) : Use I H R :=
  {u with link := fun v => restrict base g (u.link v)}

theorem inside (m : g ∈ gs) (x : I → Nat) (fit : Fits (fields gs) base x) (b : Bounds I) :
    Fits (fields gs) (restrict base g b) x ↔ Fits g.1 b x := by
  constructor
  · intro h i hi
    simpa [restrict,hi] using h i (subset gs g m i hi)
  · intro h i hi
    by_cases k : i ∈ g.1
    · simpa [restrict,k] using h i k
    · simpa [restrict,k] using fit i hi

theorem transfer (m : g ∈ gs) (u : Use I H R) (rs : List (Bounds I))
    (ok : Represents g.1 g.2 base u a rs) :
    Describes gs base a (localize base g u) (rs.map (restrict base g)) := by
  intro x fit bal
  have within : Fits g.1 base x := fun i h => fit i (subset gs g m i h)
  rw [show Allows (fields gs) (localize base g u) a x ↔ Allows g.1 u a x by
    simp only [Allows,localize,inside gs base g m x fit],ok x within (bal g m)]
  constructor
  · rintro ⟨r,h,w⟩
    exact ⟨_,List.mem_map.mpr ⟨r,h,rfl⟩,(inside gs base g m x fit r).mpr w⟩
  · rintro ⟨b,h,w⟩
    obtain ⟨r,k,rfl⟩ := List.mem_map.mp h
    exact ⟨r,k,(inside gs base g m x fit r).mp w⟩

theorem finite (m : g ∈ gs) (u : Use I H R) (ok : Valid u a) :
    ∃ rs, Describes gs base a (localize base g u) rs := by
  obtain ⟨rs,h⟩ := AllocationUses.finite g.1 g.2 base u a ok
  exact ⟨_,transfer gs base a g m u rs h⟩

end Obligations.Audit.AllocationScoped
