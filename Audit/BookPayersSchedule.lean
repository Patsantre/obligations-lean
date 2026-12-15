import Audit.BookPayersLift
namespace Obligations.Audit.BookPayers
open IndependentGuarantee.Variation ReturnCapacity

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
open ReturnRegister
variable (ls : List (RecoveryLine K)) (cs : List (Row K)) (t : Moment)


def bands (i : K) (rs : List (Slice K)) :=
  rs.map Prod.fst = free cs ∧ small rs ∧ namedOK ls cs ∧
    ∀ u, seen rs u ≤ cap ls cs u i ∧
      amount (free cs) u ≤ seen rs u + (pool ls cs u - cap ls cs u i)

def completes (i : K) (rs : List (Slice K)) :=
  ∃ ps, Legal ls cs ps ∧ extract i ps = rs

theorem necessary (i : K) (m : i ∈ ids ls cs) (rs : List (Slice K))
    (h : completes ls cs i rs) : bands ls cs i rs := by
  obtain ⟨ps,ok,rfl⟩ := h
  have d : distinct (ids ls cs) := nodup _
  refine ⟨(rowMap i ps).trans ok.1.1,?_,fun u k => Nat.le_trans (Nat.le_add_right ..) (ok.2 u k),?_⟩
  · intro r mem
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mem
    have z := apart _ i d m a.share
    rw [(ok.1.2 a ma).1] at z
    change a.share i ≤ a.row.amount
    omega
  intro u
  rw [reading]
  have bound (k : K) : used ps u k ≤ cap ls cs u k := by
    apply (cap_spec ..).mpr
    intro v later
    have mono := used_mono ps u v later k
    have l := ok.2 v k
    unfold spare
    omega
  refine ⟨bound i,?_⟩
  have sums := balanced _ ps u (fun a ma => (ok.1.2 a ma).1)
  rw [ok.1.1] at sums
  have z := apart _ i d m (used ps u)
  have a := apart _ i d m (cap ls cs u)
  have other : sum (off i (used ps u)) (ids ls cs) ≤ sum (off i (cap ls cs u)) (ids ls cs) := by
    apply sum_le
    intro k _
    by_cases e : k = i
    · simp [off,e]
    simpa [off,e] using bound k
  unfold pool
  omega

theorem sufficient (i : K) (m : i ∈ ids ls cs) (rs : List (Slice K))
    (h : bands ls cs i rs) : completes ls cs i rs := by
  obtain ⟨rows,fit,valid,all⟩ := h
  have d : distinct (ids ls cs) := nodup _
  have reserve (u : Moment) :
      amount (rs.map remainder) u ≤ sum (off i (cap ls cs u)) (ids ls cs) := by
    have a := totalSeen rs u fit
    rw [rows] at a
    have b := apart _ i d m (cap ls cs u)
    have l := (all u).2
    unfold pool at l
    omega
  have ord : Ordered (rs.map Prod.fst) := by rw [rows];exact ordered cs
  let ps := plan (ids ls cs) (rs.map remainder) (fun u => off i (cap ls cs u))
  have ok := build _ d _ (sorted rs ord) _ (monotoneOff ls cs i) reserve
  have z : ∀ u, used ps u i = 0 := by
    intro u
    exact Nat.eq_zero_of_le_zero (by simpa [off] using ok.2 u i)
  obtain ⟨qs,acc,ex,same⟩ := extend _ i m d rs ps fit ok.1 (noShare ps i z)
  rw [rows] at acc
  refine ⟨qs,⟨acc,?_⟩,ex⟩
  intro u k
  have bound : used qs u k ≤ cap ls cs u k := by
    by_cases e : k = i
    · subst k
      rw [←reading,ex]
      exact (all u).1
    rw [same _ _ e]
    simpa [off,e] using ok.2 u k
  have l := (cap_spec ..).mp bound u (by simp [Surety.Moment.before])
  have v := valid u k
  unfold spare at l
  omega

end Obligations.Audit.BookPayers
