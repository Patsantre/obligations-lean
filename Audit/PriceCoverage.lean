import Audit.PriceObservations

namespace Obligations.Audit.PriceCoverage
open ClaimTransfer PriceObservations PriceSteps ConfirmedCoverage
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (c : Denominated P I) (cut : Moment) (g : Option GrantedPart)
variable (d : Discharge.Duty String P)

def spans (xs : List PricePoint) :=
  (xs.filter fun x => !cut.before x.time).map fun x => x.span (c.scope g) 0

def fromRegister (u : Nat) :=
  ∃ x, (cash c cut g x ∨ transfer c cut g x) ∧ cut.before x.time = false ∧
    cumulative (c.scope g) x.leg x.amount u

theorem units (xs : List PricePoint) (ok : c.observations cut g = .ok xs)
    (line : d = c.line cut (c.render cut g xs)) (u : Nat) :
    (closed d.case cut cut).any (·.has u) = true ↔
      ∃ x ∈ xs, cut.before x.time = false ∧ cumulative (c.scope g) x.leg x.amount u := by
  subst d
  let a := (c.line cut []).case
  rw [← initial a cut (c.scope g) xs
    (fun x m => PriceObservations.visible c cut g x ((observations c cut g xs ok x).mp m)) u]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p,m,h⟩
    obtain ⟨e,mem,v,rfl⟩ := (member _ _ _ _).mp m
    exact ⟨e,mem,v,h⟩
  · rintro ⟨e,m,v,h⟩
    exact ⟨e.part,(member _ _ _ _).mpr ⟨e,m,v,rfl⟩,h⟩

theorem register (ok : c.snapshot cut = .ok (g,d)) (u : Nat) :
    (closed d.case cut cut).any (·.has u) = true ↔ fromRegister c cut g u := by
  obtain ⟨_,xs,h,line⟩ := c.snapshot_trace cut g d ok
  rw [units c cut g d xs h line]
  simp only [fromRegister,observations c cut g xs h]

theorem coverage (ok : c.snapshot cut = .ok (g,d)) :
    ∃ xs, c.observations cut g = .ok xs ∧ ∀ p : Subsidiary.Portion,
      p.covered (closed d.case cut cut) = p.covered (spans c cut g xs) := by
  obtain ⟨_,xs,h,line⟩ := c.snapshot_trace cut g d ok
  refine ⟨xs,h,fun p => PortionPartitionConsistency.covered_ext p _ _ ?_⟩
  intro u _ _
  apply Bool.eq_iff_iff.mpr
  rw [units c cut g d xs h line,List.any_eq_true]
  simp only [spans,List.mem_map,List.mem_filter,Bool.not_eq_true]
  constructor
  · rintro ⟨x,m,v,b⟩
    exact ⟨_,⟨x,⟨m,by simpa using v⟩,rfl⟩,b⟩
  · rintro ⟨_,⟨x,⟨m,v⟩,rfl⟩,b⟩
    exact ⟨x,m,by simpa using v,b⟩

end Obligations.Audit.PriceCoverage
