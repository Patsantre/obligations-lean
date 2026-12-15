import Audit.SnapshotBook

namespace Obligations.Audit.ChainSlices
open ClaimTransfer PriceMaxima PriceBalance ConfirmedCoverage AssignedSlices
open PortionPartitionConsistency SnapshotBook
open Surety (Moment)
variable (cut : Moment) (xs : List PricePoint) (s : Subsidiary.Portion) (face : Nat)

private theorem alone (lo hi a b : Nat) :
    rest lo hi [⟨a,b⟩] = hi-lo-(min (lo+(hi-lo)) b - max lo a) := by
  unfold rest
  rw [covered_exact]
  simp only [List.any,Bool.or_false,unitSum_piece]

def retained := face - s.hi - peak cut .retained xs

def holder := s.hi - s.lo - peak cut .acquired xs - peak cut .identity xs

theorem pieces (bound : fits cut s xs face) (prior : peak cut .prior xs = s.lo) :
    let ps := summaryParts cut s xs
    rest 0 s.lo ps = 0 ∧ rest s.lo s.hi ps = holder cut xs s ∧
    rest s.hi face ps = retained cut xs s face ∧
    rest 0 face ps = holder cut xs s + retained cut xs s face := by
  let ps := summaryParts cut s xs
  have limits := bound
  unfold fits at limits
  have before : rest 0 s.lo ps = 0 := by
    have eq : (Subsidiary.Portion.mk 0 s.lo).covered ps =
        (Subsidiary.Portion.mk 0 s.lo).covered [⟨0,s.lo⟩] := by
      apply covered_ext
      intro u _ hi
      change u < s.lo at hi
      simp [ps,summaryParts,PriceMaxima.range,PricePoint.span,Subsidiary.Portion.has,prior,hi]
    unfold rest
    rw [eq]
    exact (alone 0 s.lo 0 s.lo).trans (by simp)
  have after : rest s.hi face ps = retained cut xs s face := by
    have eq : (Subsidiary.Portion.mk s.hi face).covered ps =
        (Subsidiary.Portion.mk s.hi face).covered [⟨s.hi,s.hi+peak cut .retained xs⟩] := by
      apply covered_ext
      intro u lo _
      change s.hi ≤ u at lo
      apply Bool.eq_iff_iff.mpr
      simp [ps,summaryParts,PriceMaxima.range,PricePoint.span,Subsidiary.Portion.has,prior,lo]
      omega
    unfold rest
    rw [eq]
    apply (alone _ _ _ _).trans
    unfold retained
    omega
  have whole : rest 0 face ps = holder cut xs s + retained cut xs s face := by
    change face - 0 - CoverageMultiplicity.net face (summaryParts cut s xs) = _
    rw [formula cut s xs face bound]
    unfold total retained holder
    omega
  have eq := AssignedSlices.split 0 s.lo face ps (Nat.zero_le _) (by omega)
  rw [AssignedSlices.split s.lo s.hi face ps (by omega) (by omega)] at eq
  exact ⟨before,by change rest s.lo s.hi ps = _; omega,after,whole⟩

variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (price : Denominated P I) (g : GrantedPart) (d : Discharge.Duty String P)

theorem read (ok : price.snapshot cut = .ok (some g,d))
    (obs : price.observations cut (some g) = .ok xs) (n a b z : Nat)
    (all : (book d).remaining d.target cut cut = .ok n)
    (early : (book d).remaining d.target cut cut (.part ⟨0,g.part.lo⟩) = .ok a)
    (sold : (book d).remaining d.target cut cut (.part g.part) = .ok b)
    (kept : (book d).remaining d.target cut cut (.part ⟨g.part.hi,price.chain.base.claim.quantity⟩) = .ok z) :
    a = 0 ∧ b = holder cut xs g.part ∧ z = retained cut xs g.part price.chain.base.claim.quantity ∧
      n = b + z := by
  obtain ⟨p,h,size⟩ := plain price cut _ d ok
  have grant := (price.snapshot_trace cut _ d ok).1
  obtain ⟨ys,e,same⟩ := summary cut price _ d ok
  have eq := Except.ok.inj (e.symm.trans obs)
  subst ys
  have parts := pieces cut xs g.part _ (ChainBalance.bounds price cut g grant xs obs)
    (PriorPeak.exact price cut g grant xs obs)
  have portion := AssignedSlices.part (book d) d.target cut cut d.case (history cut d h) p
    (by simp [Moment.before])
  have ea := portion _ _ _ early
  have eb := portion g.part.lo g.part.hi _ sold
  have ez := portion _ _ _ kept
  have whole := BookCoverage.balance (book d) d.target cut cut d d.case n
    (by simp [Moment.before]) p (find d) (history cut d h) all
  unfold BookCoverage.ended Delay.Case.whole at whole
  unfold rest at ea eb ez
  rw [size,same] at whole
  rw [same] at ea eb ez
  simp only [Denominated.scope,Option.map,Option.getD] at ea eb ez whole
  obtain ⟨r,t,u,w⟩ := parts
  unfold rest at r t u w
  exact ⟨ea.trans r,eb.trans t,ez.trans u,by omega⟩

end Obligations.Audit.ChainSlices
