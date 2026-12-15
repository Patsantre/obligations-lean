import Audit.BookRevisitCheck
namespace Obligations.Audit.BookRevisit
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister
open BookPayers (Slice extract completes)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
variable (ls : List (RecoveryLine K)) (old new : List (Row K))
variable (lock : K → Bool) (ps qs : List (Posting K))

theorem refl : refines old old := ⟨rfl,fun _ _ => Nat.le_refl _⟩
theorem chain (later : List (Row K)) (a : refines old new) (b : refines new later) :
    refines old later := ⟨a.1.trans b.1,fun t i => Nat.le_trans (a.2 t i) (b.2 t i)⟩

theorem again (h : refines old new) (ok : Legal ls old ps)
    (got : reconsider ls new lock ps = some qs) :
    reconsider ls new lock qs = some qs := by
  have law := (sound_result _ _ _ _ _ _ h ok got).1
  rw [reconsider,if_pos ((clear_iff _ _ _ _ (refl new) law).mpr law)]

theorem moved (h : refines old new) (ok : Legal ls old ps) :
    reconsider ls new lock ps = some ps ↔ Legal ls new ps := by
  refine ⟨fun got => (sound_result _ _ _ _ _ _ h ok got).1,?_⟩
  intro law
  rw [reconsider,if_pos ((clear_iff _ _ _ _ h ok).mpr law)]

theorem equivalent (same : preserves lock ps qs) :
    possible ls new lock ps ↔ possible ls new lock qs := by
  constructor
  · rintro ⟨r,good,p⟩
    exact ⟨r,good,fun i e => (same i e).symm.trans (p i e)⟩
  rintro ⟨r,good,p⟩
  exact ⟨r,good,fun i e => (same i e).trans (p i e)⟩

theorem path (later : List (Row K)) (a : refines old new) (b : refines new later)
    (ok : Legal ls old ps) :
    (∃ out, reconsider ls later lock ps = some out) ↔
    ∃ mid out, reconsider ls new lock ps = some mid ∧ reconsider ls later lock mid = some out := by
  rw [success _ _ _ _ _ (chain _ _ _ a b) ok]
  constructor
  · rintro ⟨r,good,p⟩
    obtain ⟨mid,got⟩ := (success _ _ _ _ _ a ok).mpr ⟨r,restrict _ _ _ b _ good,p⟩
    have m := sound_result _ _ _ _ _ _ a ok got
    obtain ⟨out,e⟩ := (success _ _ _ _ _ b m.1).mpr
      ((equivalent ls later lock ps mid m.2).mp ⟨r,good,p⟩)
    exact ⟨mid,out,got,e⟩
  rintro ⟨mid,out,g,k⟩
  have m := sound_result _ _ _ _ _ _ a ok g
  exact (equivalent _ _ _ _ _ m.2).mpr ((success _ _ _ _ _ b m.1).mp ⟨out,k⟩)

end Obligations.Audit.BookRevisit
