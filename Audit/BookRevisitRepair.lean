import Audit.BookRevisitBudget
namespace Obligations.Audit.BookRevisit
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister
open BookPayers (Slice extract completes)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
variable (ls : List (RecoveryLine K)) (old new : List (Row K))
variable (lock : K → Bool) (ps qs : List (Posting K))

def restPlan :=
  plan (ids ls new) (ps.map (residue lock (ids ls new))) (capacity ls new lock)

def repair := stitch lock ps (restPlan ls new lock ps)

theorem sufficient (h : refines old new) (ok : Legal ls old ps)
    (valid : review ls new = true) (bounds : ∀ t, enough ls new lock ps t) :
    Legal ls new (repair ls new lock ps) ∧ preserves lock ps (repair ls new lock ps) := by
  let ks := ids ls new
  let rs := ps.map (residue lock ks)
  let out := restPlan ls new lock ps
  have before := transfer _ _ _ _ ok h.1
  have ord : Ordered rs := ordered_left lock ps ks (by rw [before.1];exact ordered new)
  have all (t : Moment) : amount rs t ≤ sum (capacity ls new lock t) ks := by
    change amount (ps.map (residue lock ks)) t ≤ _
    rw [left_total]
    exact (bounds t).2
  have witness : Works ks rs (capacity ls new lock) out :=
    build ks (nodup _) rs ord _ (monotone_capacity _ _ _) all
  have no (k : K) (lk : lock k = true) : ∀ q ∈ out, q.share k = 0 := by
    apply BookPayers.noShare
    intro t
    simpa [capacity,loose,lk] using witness.2 t k
  obtain ⟨acc,saved,usage⟩ := stitched lock ps out ks ⟨rfl,before.2⟩ witness.1 no
  rw [before.1] at acc
  refine ⟨⟨acc,?_⟩,saved⟩
  intro t k
  have a := (sound _ _ valid).2 t k
  have b : used (repair ls new lock ps) t k ≤ cap ls new t k := by
    rw [repair,usage]
    have l := witness.2 t k
    cases lk : lock k with
    | false => simpa [keep,loose,capacity,lk] using l
    | true =>
      have z : used out t k = 0 := by simpa [loose,capacity,lk] using l
      change keep lock (used ps t) k + used out t k ≤ _
      rw [z,Nat.add_zero,keep,if_pos lk]
      by_cases m : k ∈ ids ls new
      · exact (bounds t).1 k m lk
      have miss : ¬ supported ls k := fun e => m (present _ _ _ e)
      have g := ok.2 t k
      rw [empty ls t k miss] at g
      omega
  have l := (cap_spec ..).mp b t (by simp [Surety.Moment.before])
  unfold spare at l
  omega

end Obligations.Audit.BookRevisit
