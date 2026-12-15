import Audit.PriceMaxima
import Audit.CoverageMultiplicity

namespace Obligations.Audit.PriceBalance
open ClaimTransfer PriceMaxima ConfirmedCoverage CoverageMultiplicity
open Surety (Moment)
variable (cut : Moment) (s : Subsidiary.Portion) (xs : List PricePoint) (face : Nat)

def fits :=
  peak cut .prior xs ≤ s.lo ∧ s.lo ≤ s.hi ∧ s.hi + peak cut .retained xs ≤ face ∧
  s.lo + peak cut .acquired xs ≤ s.hi ∧ s.lo + peak cut .identity xs ≤ s.hi

def compressed : List Subsidiary.Portion :=
  [⟨0,peak cut .prior xs⟩,
   ⟨s.lo,min (s.lo + peak cut .acquired xs) (s.hi - peak cut .identity xs)⟩,
   ⟨s.hi - peak cut .identity xs,s.hi⟩,⟨s.hi,s.hi + peak cut .retained xs⟩]

theorem same (inside : s.lo + peak cut .acquired xs ≤ s.hi) (p : Subsidiary.Portion) :
    p.covered (summaryParts cut s xs) = p.covered (compressed cut s xs) := by
  apply PortionPartitionConsistency.covered_ext
  intro u _ _
  apply Bool.eq_iff_iff.mpr
  simp [summaryParts,compressed,range,PricePoint.span,List.any,Subsidiary.Portion.has]
  omega

private theorem disjoint (a b c d e f u : Nat) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (de : d ≤ e) :
    hits [⟨0,a⟩,⟨b,c⟩,⟨d,e⟩,⟨e,f⟩] u ≤ 1 := by
  by_cases h : u < a
  · have hb : ¬ b ≤ u := by omega
    simp [hits,List.filter,Subsidiary.Portion.has,h,hb,show ¬d ≤ u by omega,show ¬e ≤ u by omega]
  by_cases hd : u < d
  · simp [hits,List.filter,Subsidiary.Portion.has,h,show ¬d ≤ u by omega,show ¬e ≤ u by omega]
    split <;> simp
  by_cases he : u < e
  · simp [hits,List.filter,Subsidiary.Portion.has,h,show ¬u < c by omega,show ¬e ≤ u by omega,he,show d ≤ u by omega]
  simp [hits,List.filter,Subsidiary.Portion.has,h,show ¬u < c by omega,he,show e ≤ u by omega]
  split <;> simp

def total :=
  peak cut .prior xs + min (s.hi-s.lo) (peak cut .acquired xs + peak cut .identity xs) +
    peak cut .retained xs

theorem formula (bound : fits cut s xs face) :
    net face (summaryParts cut s xs) = total cut s xs := by
  unfold fits at bound
  unfold net
  rw [same cut s xs bound.2.2.2.1]
  have once : Once face (compressed cut s xs) := by
    intro u _
    apply disjoint <;> omega
  rw [← net,← (once_iff _ _).mp once]
  simp [compressed,gross,total]
  omega

theorem snapshot {P I : Type} [DecidableEq P] [DecidableEq I]
    (c : Denominated P I) (g : Option GrantedPart) (d : Discharge.Duty String P)
    (ok : c.snapshot cut = .ok (g,d)) (obs : c.observations cut g = .ok xs)
    (bound : fits cut (c.scope g) xs c.chain.base.claim.quantity) :
    net c.chain.base.claim.quantity (closed d.case cut cut) = total cut (c.scope g) xs := by
  obtain ⟨ys,h,e⟩ := summary cut c g d ok
  have eq := Except.ok.inj (h.symm.trans obs)
  subst ys
  exact (e _).trans (formula _ _ _ _ bound)

end Obligations.Audit.PriceBalance
