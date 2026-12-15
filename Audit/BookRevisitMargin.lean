import Audit.BookRevisitConflict
namespace Obligations.Audit.BookRevisit
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister
open BookPayers (Slice extract completes)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
variable (ls : List (RecoveryLine K)) (old new : List (Row K))

open DatedObservations
variable (ps : List (Posting K)) (t : Moment) (i : K)

def margin (a : Moment) := gross ls a i - (direct old a i + used ps a i)
def ceiling := low (margin ls old ps i) t (origin :: dates ls old)

theorem ceiling_iff (ok : Legal ls old ps) (n : Nat) :
    n ≤ ceiling ls old ps t i ↔
      ∀ a : Moment, a.before t = false → n ≤ margin ls old ps i a := by
  rw [ceiling,low_spec]
  constructor
  · rintro ⟨start,each⟩ a le
    obtain ⟨b,m,_,eq⟩ := representative (t :: dates ls old) a
    have sameTime (x : Moment) (h : x ∈ dates ls old) := eq x (.tail _ h)
    obtain ⟨g,d,_⟩ := stable ls old b a sameTime
    have u : used ps b i = used ps a i := by
      apply same (fun r : Posting K => r.row.atTime) (fun r => r.share i) ps
      intro x mx
      apply sameTime
      apply List.mem_append_of_mem_right
      rw [←ok.1.1]
      simpa only [List.map_map,Function.comp] using mx
    have past := (eq _ (.head _)).trans le
    have z : n ≤ margin ls old ps i b := by
      rcases List.mem_cons.mp m with e|m
      · exact each b (by simp [e]) past
      rcases List.mem_cons.mp m with e|m
      · exact e.symm ▸ start
      exact each _ (.tail _ m) past
    unfold margin at *
    rwa [g,d,u] at z
  intro h
  exact ⟨h _ (by simp [Surety.Moment.before]),fun a _ => h a⟩

theorem added (r : Row K) (named : r.demand = some i) :
    refines old (r::old) := by
  refine ⟨by simp [free,named],fun a k => ?_⟩
  simp [direct,tally]
  split <;> omega

theorem exact_ceiling (ok : Legal ls old ps) (r : Row K) (named : r.demand = some i) :
    Legal ls (r::old) ps ↔ r.amount ≤ ceiling ls old ps r.atTime i := by
  rw [survives _ _ _ (added old _ r named) _ ok,ceiling_iff _ _ _ _ _ ok]
  constructor
  · intro h a le
    have k := h a i
    simpa [direct,tally,named,le,margin] using k
  intro h a k
  by_cases e : k = i
  · subst k
    cases le : a.before r.atTime
    · simpa [direct,tally,named,le,margin] using h a le
    simp [direct,tally,le]
  simp [direct,tally,named,Ne.symm e]

end Obligations.Audit.BookRevisit
