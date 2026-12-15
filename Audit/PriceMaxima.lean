import Audit.PriceCoverage

namespace Obligations.Audit.PriceMaxima
open ClaimTransfer PriceCoverage PriceSteps ConfirmedCoverage
open Surety (Moment)
variable (cut : Moment) (scope : Subsidiary.Portion)

def peak (leg : PriceLeg) : List PricePoint → Nat
  | [] => 0
  | x :: xs => if x.leg = leg ∧ cut.before x.time = false then
      max x.amount (peak leg xs) else peak leg xs

def range (leg : PriceLeg) (n : Nat) :=
  (PricePoint.mk leg "" ⟨0,0⟩ n).span scope 0

def summaryParts (xs : List PricePoint) :=
  [PriceLeg.prior,.acquired,.retained,.identity].map fun k => range scope k (peak cut k xs)

theorem maximum (k : PriceLeg) (xs : List PricePoint) (u : Nat) :
    cumulative scope k (peak cut k xs) u ↔
      ∃ x ∈ xs, x.leg = k ∧ cut.before x.time = false ∧ cumulative scope k x.amount u := by
  induction xs with
  | nil => cases k <;> simp [peak,cumulative,PricePoint.span,Subsidiary.Portion.has] <;> omega
  | cons x xs ih =>
    have join (a b : Nat) : cumulative scope k (max a b) u ↔
        cumulative scope k a u ∨ cumulative scope k b u := by
      cases k <;> simp [cumulative,PricePoint.span,Subsidiary.Portion.has] <;> omega
    by_cases v : x.leg = k ∧ cut.before x.time = false
    · rw [peak,if_pos v,join,ih]
      simp [v.1,v.2]
    · rw [peak,if_neg v,ih]
      simp
      exact fun a b => False.elim (v ⟨a,b⟩)

theorem unit (xs : List PricePoint) (u : Nat) :
    (summaryParts cut scope xs).any (·.has u) = true ↔
      ∃ x ∈ xs, cut.before x.time = false ∧ cumulative scope x.leg x.amount u := by
  rw [List.any_eq_true]
  simp only [summaryParts,List.mem_map]
  constructor
  · rintro ⟨_,⟨k,_,rfl⟩,h⟩
    obtain ⟨x,m,rfl,v,p⟩ := (maximum cut scope k xs u).mp h
    exact ⟨x,m,v,p⟩
  · rintro ⟨x,m,v,p⟩
    exact ⟨_,⟨x.leg,by cases x.leg <;> simp,rfl⟩,
      (maximum cut scope x.leg xs u).mpr ⟨x,m,rfl,v,p⟩⟩

theorem summary {P I : Type} [DecidableEq P] [DecidableEq I]
    (c : Denominated P I) (g : Option GrantedPart) (d : Discharge.Duty String P)
    (ok : c.snapshot cut = .ok (g,d)) :
    ∃ xs, c.observations cut g = .ok xs ∧ ∀ p : Subsidiary.Portion,
      p.covered (closed d.case cut cut) = p.covered (summaryParts cut (c.scope g) xs) := by
  obtain ⟨_,xs,h,line⟩ := c.snapshot_trace cut g d ok
  refine ⟨xs,h,fun p => PortionPartitionConsistency.covered_ext p _ _ ?_⟩
  intro u _ _
  exact Bool.eq_iff_iff.mpr ((units c cut g d xs h line u).trans (unit cut _ xs u).symm)

end Obligations.Audit.PriceMaxima
