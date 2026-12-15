import Audit.StageContainment

namespace Obligations.Audit.PostingCapacity
open Setoff Discharge ConfirmedCoverage CoverageMultiplicity PortionPartitionConsistency
open JournalDelta AssignedSlices
open Subsidiary (Portion)
open Surety (Moment)

theorem count (lo hi : Nat) (old ps : List Portion)
    (low : ∀ p ∈ ps, lo ≤ p.lo)
    (clean : JournalIntervals.separate hi ps old = true) :
    net hi ps ≤ rest lo hi old := by
  have step (u : Nat) (lt : u < hi) (yes : ps.any (·.has u) = true) :
      lo ≤ u ∧ old.any (·.has u) = false := by
    obtain ⟨p,m,h⟩ := List.any_eq_true.mp yes
    refine ⟨Nat.le_trans (low p m) (by simp [Portion.has] at h; exact h.1),?_⟩
    cases e : old.any (·.has u) with
    | false => rfl
    | true =>
      obtain ⟨q,mq,t⟩ := List.any_eq_true.mp e
      have separate := List.all_eq_true.mp (List.all_eq_true.mp clean p m) q mq
      rw [(JournalIntervals.clear_iff ..).mp separate u lt h] at t
      contradiction
  clear clean
  simp only [net,rest,covered_exact,Nat.sub_zero]
  induction hi with
  | zero => simp [unitSum]
  | succ hi ih =>
    have prev := ih (fun u lt => step u (by omega))
    rw [unitSum,Nat.zero_add]
    by_cases small : hi < lo
    · have off : ps.any (·.has hi) = false := by
        cases e : ps.any (·.has hi)
        · rfl
        exact False.elim (Nat.not_le.mpr small (step hi (by omega) e).1)
      rw [show hi+1-lo = hi-lo by omega,off]
      simpa using prev
    rw [show hi+1-lo = hi-lo+1 by omega,unitSum,show lo+(hi-lo) = hi by omega]
    cases hit : ps.any (·.has hi) with
    | false =>
      cases old.any (·.has hi) <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega
    | true =>
      have free := (step hi (by omega) hit).2
      have bound : (Portion.mk lo hi).covered old ≤ hi-lo := BookCoverage.covered_le _ _
      rw [covered_exact] at bound
      dsimp only at bound
      rw [free]
      simp only [Bool.false_eq_true,if_false,if_true]
      omega

variable {P : Type} [DecidableEq P]
theorem capacity (b : Book String P) (n : Notice P) (holder : P) (seen : Moment)
    (d : Duty String P) (l : Result P) (p grant : Portion) (id : String)
    (delivery : n.delivered = some seen) (part : n.passive.extent = .part p)
    (inside : ∀ u, p.has u = true → grant.has u = true)
    (run : postAssigned b n holder seen = .ok l)
    (found : l.book.findDuty n.passive.target = .ok d) :
    l.applied id ≤ rest grant.lo grant.hi (closed d.case seen seen) := by
  obtain ⟨xs,_,sound,replay⟩ := SetoffStages.assigned n seen b holder l run
  have all : ∀ s ∈ xs, s.notice = n ∧ seen.before s.effective = false ∧ s.decision = seen :=
    fun s m => ⟨(sound s m).1,(sound s m).2.1,SetoffStages.sameDay n seen xs sound delivery s m⟩
  have trace := StageLinks.replay n seen xs _ _ all replay
  have fresh := StageFresh.replay n seen d xs b l all found replay
  obtain ⟨once,sep⟩ := StageFresh.intervals seen d _ id grant.hi fresh
  have limits : ∀ q ∈ journal l id, grant.lo ≤ q.lo ∧ q.hi ≤ grant.hi := by
    intro q m
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp m
    have h := (List.mem_filter.mp mem).1
    have pos := StageContainment.positive n seen trace x (MoveDates.reverseMember (by simpa using h))
    exact StageContainment.limits grant x pos (fun u hit =>
      inside u (StageContainment.included n seen p b holder l part run x h u hit))
  have top := (beyondZero grant.hi (journal l id)).mpr (fun q m _ => (limits q m).2)
  have ex : excess grant.hi (journal l id) = 0 := (JournalIntervals.noRepeats ..).mp once
  rw [posted grant.hi,top,ex]
  exact count _ _ _ _ (fun q m => (limits q m).1) sep

end Obligations.Audit.PostingCapacity
