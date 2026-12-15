import Audit.BookRevisitPath
namespace Obligations.Audit.BookRevisit
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister
open BookPayers (Slice extract completes)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
variable (ls : List (RecoveryLine K)) (old new : List (Row K))
variable (lock : K → Bool) (ps qs : List (Posting K))

def increasing : List (Row K) → List (List (Row K)) → List (Row K) → Prop
  | a,[],z => refines a z
  | a,b::bs,z => refines a b ∧ increasing b bs z

theorem lastRefines (steps : List (List (Row K))) (h : increasing old steps new) :
    refines old new := by
  induction steps generalizing old with
  | nil => exact h
  | cons b bs ih => exact chain _ _ _ h.1 (ih b h.2)

def follow : List (List (Row K)) → List (Posting K) → Option (List (Posting K))
  | [],p => reconsider ls new lock p
  | a::xs,p => (reconsider ls a lock p).bind (follow xs)

theorem final_sound (steps : List (List (Row K))) (h : increasing old steps new)
    (ok : Legal ls old ps) (done : follow ls new lock steps ps = some qs) :
    Legal ls new qs ∧ preserves lock ps qs := by
  induction steps generalizing old ps with
  | nil => exact sound_result _ _ _ _ _ _ h ok done
  | cons a steps ih =>
    rw [follow] at done
    cases mid : reconsider ls a lock ps with
    | none => simp [mid] at done
    | some r =>
      have next := sound_result _ _ _ _ _ _ h.1 ok mid
      have endAt := ih a r h.2 next.1 (by simpa [mid] using done)
      exact ⟨endAt.1,fun k e => (next.2 k e).trans (endAt.2 k e)⟩

theorem path_iff (steps : List (List (Row K))) (h : increasing old steps new)
    (ok : Legal ls old ps) :
    (∃ out, follow ls new lock steps ps = some out) ↔ possible ls new lock ps := by
  induction steps generalizing old ps with
  | nil => exact success _ _ _ _ _ h ok
  | cons a steps ih =>
    constructor
    · rintro ⟨out,eq⟩
      exact ⟨out,final_sound _ _ _ _ _ _ _ h ok eq⟩
    intro can
    have first : possible ls a lock ps := by
      obtain ⟨r,good,same⟩ := can
      exact ⟨r,restrict _ _ _ (lastRefines _ _ _ h.2) _ good,same⟩
    obtain ⟨r,e⟩ := (success _ _ _ _ _ h.1 ok).mpr first
    have middle := sound_result _ _ _ _ _ _ h.1 ok e
    obtain ⟨out,done⟩ := (ih a r h.2 middle.1).mpr ((equivalent _ _ _ _ _ middle.2).mp can)
    exact ⟨out,by simp [follow,e,done]⟩

end Obligations.Audit.BookRevisit
