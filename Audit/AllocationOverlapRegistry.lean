import Audit.AllocationEquations
import Audit.AllocationBook
import Audit.AllocationScoped

namespace Obligations.Audit.AllocationOverlapRegistry
open Consistency AllocationGroups AllocationSearch AllocationScoped AllocationUses
open AllocationCoordinates (Rule)
open ReturnCapacity (sum)
variable {I J K H R : Type} [DecidableEq I]
variable (gs : List (Group I)) (base : Bounds I) (a : Assessment H R)
variable (uses : J → Use I H R) (checks : K → Group I)

inductive Standard : Use I H R → Prop where
  | global (u) : AllocationBook.Standard (fields gs) base a u → Standard u
  | scopedRule (g) (u) : g ∈ gs → AllocationBook.Standard g.1 base a u →
      Standard (localize base g u)

theorem describe (u : Use I H R) (std : Standard gs base a u) :
    ∃ test : I → Rule, ∀ x, Fits (fields gs) base x → Balanced gs x →
      (Allows (fields gs) u a x ↔ ∀ i ∈ fields gs, (test i).permits (x i)) := by
  cases std with
  | global u s =>
    obtain ⟨test,h⟩ := AllocationBook.describe _ (amount gs) _ _ _ s
    exact ⟨test,fun x fit bal => h x fit (total gs x bal)⟩
  | scopedRule g u m s =>
    obtain ⟨test,h⟩ := AllocationBook.describe _ g.2 _ _ _ s
    refine ⟨fun i => if i ∈ g.1 then test i else .interval (base.low i) (base.high i),?_⟩
    intro x fit bal
    have localFit : Fits g.1 base x := fun i mi => fit i (subset gs g m i mi)
    rw [show Allows (fields gs) (localize base g u) a x ↔ Allows g.1 u a x by
      simp only [Allows,localize,inside gs base g m x fit],h x localFit (bal g m)]
    constructor
    · intro ok i mi
      dsimp only
      split
      · exact ok i (by assumption)
      · exact fit i mi
    · intro ok i mi
      simpa only [if_pos mi] using ok i (subset gs g m i mi)

def Together (js : List J) (ks : List K) :=
  ∃ x, Fits (fields gs) base x ∧ Balanced gs x ∧
    (∀ k ∈ ks, sum x (checks k).1 = (checks k).2) ∧
    ∀ j ∈ js, Allows (fields gs) (uses j) a x

theorem registry (std : ∀ j, Standard gs base a (uses j))
    (inc : ∀ k i, i ∈ (checks k).1 → i ∈ fields gs) :
    (∃ x, Full gs base a uses x ∧ ∀ k, sum x (checks k).1 = (checks k).2) ↔
      ∀ (js : List J) (ks : List K), js.length ≤ max 3 (2 * (fields gs).length) →
        ks.length ≤ (fields gs).length + 1 → Together gs base a uses checks js ks := by
  constructor
  · rintro ⟨x,⟨bal,w⟩,eq⟩ js ks _ _
    obtain ⟨fit,_,all⟩ := (AllocationUses.lift ..).mpr w
    exact ⟨x,fit,bal,fun k _ => eq k,fun j _ => all j⟩
  intro small
  obtain ⟨ks,len,cover⟩ := AllocationEquations.reduce _ checks inc
  let P := fun x => Balanced gs x ∧ ∀ k, sum x (checks k).1 = (checks k).2
  have rep (j : J) : ∃ test : I → Rule, ∀ x, Fits (fields gs) base x → P x →
      (Allows (fields gs) (uses j) a x ↔ ∀ i ∈ fields gs, (test i).permits (x i)) := by
    obtain ⟨test,h⟩ := describe _ _ _ _ (std j)
    exact ⟨test,fun x fit p => h x fit p.1⟩
  have ok := (AllocationCoordinates.constrained (fields gs) base a uses P rep).mpr
  have existsPlan : ∃ x, Fits (fields gs) base x ∧ P x ∧ ∀ j, Allows (fields gs) (uses j) a x := by
    apply ok
    intro js size
    obtain ⟨x,fit,bal,eq,h⟩ := small js ks size len
    exact ⟨x,fit,⟨bal,cover x eq⟩,h⟩
  obtain ⟨x,fit,⟨bal,eq⟩,all⟩ := existsPlan
  exact ⟨x,⟨bal,(AllocationUses.lift ..).mp ⟨fit,total gs x bal,all⟩⟩,eq⟩

end Obligations.Audit.AllocationOverlapRegistry
