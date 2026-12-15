import Audit.BookRevisitCombine
namespace Obligations.Audit.BookRevisit
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister
open BookPayers (Slice extract completes)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
variable (ls : List (RecoveryLine K)) (old new : List (Row K))
variable (lock : K → Bool) (ps qs : List (Posting K))

def enough (t : Moment) :=
  (∀ k ∈ ids ls new, lock k = true → used ps t k ≤ cap ls new t k) ∧
    sum (loose lock (used ps t)) (ids ls new) ≤ sum (capacity ls new lock t) (ids ls new)

def possible := ∃ qs, Legal ls new qs ∧ preserves lock ps qs

theorem paid_limit (ok : Legal ls new qs) (t : Moment) (k : K) :
    used qs t k ≤ cap ls new t k := by
  apply (cap_spec ..).mpr
  intro u past
  have a := used_mono qs t u past k
  have b := ok.2 u k
  unfold spare
  omega

theorem necessary (h : refines old new) (ok : Legal ls old ps)
    (yes : possible ls new lock ps) : review ls new = true ∧ ∀ t, enough ls new lock ps t := by
  obtain ⟨qs,valid,same⟩ := yes
  refine ⟨complete _ _ qs valid,fun t => ⟨?_,?_⟩⟩
  · intro k _ lk
    rw [←BookPayers.reading,same k lk,BookPayers.reading]
    exact paid_limit _ _ _ valid t k
  let ks := ids ls new
  have before := transfer _ _ _ _ ok h.1
  have eq : sum (used ps t) ks = sum (used qs t) ks := by
    rw [balanced ks ps t (fun a ma => (before.2 a ma).1),
      balanced ks qs t (fun a ma => (valid.1.2 a ma).1),before.1,valid.1.1]
  have l := partition lock ks (used ps t)
  rw [retained _ _ _ same] at l
  have r := partition lock ks (used qs t)
  have bound : sum (loose lock (used qs t)) ks ≤ sum (capacity ls new lock t) ks := by
    apply sum_le
    intro k _
    cases e : lock k <;> simp [loose,capacity,e,paid_limit ls new qs valid t k]
  change sum (loose lock (used ps t)) ks ≤ sum (capacity ls new lock t) ks
  omega

end Obligations.Audit.BookRevisit
