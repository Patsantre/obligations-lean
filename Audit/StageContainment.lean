import Audit.StageFresh
import Audit.SetoffStages

namespace Obligations.Audit.StageContainment
open Setoff Discharge CoverageMultiplicity
open Surety (Moment)
open Subsidiary (Portion)
variable {P : Type} [DecidableEq P]
variable (n : Notice P) (seen : Moment) (p : Portion)
variable {base : Book String P}

/-- Любая единица незакрытого остатка находится в исходном участке. -/
theorem inside (c : Delay.Case String P) (cut : Moment) (ys : List Portion)
    (opened : c.openParts p cut seen = .ok ys) (u : Nat) (hit : 0 < hits ys u) :
    p.has u = true := by
  obtain ⟨q,m,v,read,lo,hi⟩ :=
    (OpenPartsConsistency.open_parts_exact c p cut seen .atEvent false ys opened u).2.mp hit
  have cap := OpenPartsConsistency.position_bound _ _ _ _ _ _ _ read
  obtain ⟨start,stop⟩ := PortionPartitionConsistency.pieces_limits p _ _ q m
  simp [Portion.has]
  omega

theorem step (s : Stage P) (bound : SetoffStages.Bounds s)
    (part : s.notice.passive.extent = .part p) (w z : Working base seen)
    (run : s.post w seen = .ok z) (u : Nat) (outside : p.has u = false) :
    Match.unitCount z.entries false u = Match.unitCount w.entries false u := by
  rcases StageLinks.growth seen s w z run with rfl | ⟨c,ys,left,_,opened,_,count⟩
  · rfl
  have le := StageFresh.bound u left ys
  rw [count]
  by_cases pos : 0 < hits ys u
  · have yes := bound p part u (inside seen _ c _ ys opened u pos)
    rw [yes] at outside
    contradiction
  omega

theorem chain (xs : List (Stage P)) (w z : Working base seen)
    (all : ∀ s ∈ xs, s.notice = n ∧ SetoffStages.Bounds s)
    (part : n.passive.extent = .part p)
    (run : PostedInSequence seen xs w z) (u : Nat) (outside : p.has u = false) :
    Match.unitCount z.entries false u = Match.unitCount w.entries false u := by
  induction xs generalizing w with
  | nil => cases run; rfl
  | cons s xs ih =>
    obtain ⟨eq,bound⟩ := all s (.head _)
    obtain ⟨next,h,_,tail⟩ := run
    exact (ih next (fun a m => all a (.tail _ m)) tail).trans
      (step seen p s bound (by rw [eq,part]) w next h u outside)

theorem posted (b : Book String P) (holder : P) (o : Result P)
    (part : n.passive.extent = .part p)
    (run : postAssigned b n holder seen = .ok o) (u : Nat) (outside : p.has u = false) :
    Match.unitCount o.entries false u = 0 := by
  obtain ⟨xs,_,ok,last,h,rfl⟩ := SetoffStages.assigned n seen b holder o run
  have eq := chain n seen p xs _ last (fun s m => ⟨(ok s m).1,(ok s m).2.2.1⟩) part h u outside
  change Match.unitCount last.entries.reverse false u = 0
  rw [StageFresh.reverse]
  exact eq

theorem positive {rows source : List (Record String P)} {ms : List Match}
    (trace : StageLinks.Trace n seen source rows ms) (x : Match) (m : x ∈ ms) : 0 < x.units := by
  induction trace with
  | start => contradiction
  | add _ y _key _id _time _decision pos ih =>
    rcases List.mem_cons.mp m with rfl | old
    · exact pos
    exact ih old

theorem included (b : Book String P) (holder : P) (o : Result P)
    (part : n.passive.extent = .part p)
    (run : postAssigned b n holder seen = .ok o) (x : Match) (m : x ∈ o.entries)
    (u : Nat) (hit : x.passivePart.has u = true) : p.has u = true := by
  cases h : p.has u with
  | true => rfl
  | false =>
    have zero := posted n seen p b holder o part run u h
    change (o.entries.filter (fun y => y.passivePart.has u)).length = 0 at zero
    have mem : x ∈ o.entries.filter (fun y => y.passivePart.has u) := List.mem_filter.mpr ⟨m,hit⟩
    cases t : o.entries.filter (fun y => y.passivePart.has u) <;> simp [t] at mem zero

theorem limits (x : Match) (pos : 0 < x.units)
    (withinPart : ∀ u, x.passivePart.has u = true → p.has u = true) :
    p.lo ≤ x.passivePart.lo ∧ x.passivePart.hi ≤ p.hi := by
  have lo := withinPart x.passiveStart (by simp [Portion.has,Match.passivePart]; omega)
  have hi := withinPart (x.passiveStart+x.units-1) (by simp [Portion.has,Match.passivePart]; omega)
  simp [Portion.has,Match.passivePart] at lo hi ⊢
  omega

end Obligations.Audit.StageContainment
