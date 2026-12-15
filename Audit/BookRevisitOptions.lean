import Audit.BookRevisitTest
namespace Obligations.Audit.BookRevisit
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister
open BookPayers (Slice extract completes)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
variable (ls : List (RecoveryLine K)) (old new : List (Row K))
variable (lock : K → Bool) (ps qs : List (Posting K))

def optionAt (rule : List (Posting K) → Prop) :=
  Legal ls new qs ∧ preserves lock ps qs ∧ rule qs

def admissiblePath (rule : List (Posting K) → Prop) :
    List (Posting K) → List (List (Row K)) → List (Posting K) → Prop
  | p,[],q => optionAt ls new lock p q rule
  | p,a::as_,q =>
    ∃ r, optionAt ls a lock p r rule ∧ admissiblePath rule r as_ q

theorem options (rule : List (Posting K) → Prop) (steps : List (List (Row K)))
    (inc : increasing old steps new) :
    admissiblePath ls new lock rule ps steps qs ↔ optionAt ls new lock ps qs rule := by
  induction steps generalizing old ps with
  | nil => rfl
  | cons a steps ih =>
    constructor
    · rintro ⟨mid,⟨_,same,_⟩,more⟩
      obtain ⟨l,saved,yes⟩ := (ih a mid inc.2).mp more
      exact ⟨l,fun k h => (same k h).trans (saved k h),yes⟩
    rintro ⟨l,saved,yes⟩
    exact ⟨qs,⟨restrict ls a new (lastRefines _ _ _ inc.2) qs l,saved,yes⟩,
      (ih a qs inc.2).mpr ⟨l,fun _ _ => rfl,yes⟩⟩

def established (rule claim : List (Posting K) → Prop) :=
  (∃ q, optionAt ls new lock ps q rule) ∧
    ∀ q, optionAt ls new lock ps q rule → claim q

theorem decided (rule claim : List (Posting K) → Prop)
    (yes : established ls new lock ps rule claim) :
    ¬ established ls new lock ps rule (fun q => ¬ claim q) := by
  intro no
  obtain ⟨q,h⟩ := yes.1
  exact no.2 q h (yes.2 q h)

theorem stable_claim (a : refines old new) (rule claim : List (Posting K) → Prop)
    (before : established ls old lock ps rule claim)
    (existsNow : ∃ q, optionAt ls new lock ps q rule) :
    established ls new lock ps rule claim :=
  ⟨existsNow,fun q ok => before.2 q ⟨restrict _ _ _ a _ ok.1,ok.2⟩⟩

theorem outcomes (rule claim : List (Posting K) → Prop) (steps : List (List (Row K)))
    (inc : increasing old steps new) :
    established ls new lock ps rule claim ↔
      (∃ q, admissiblePath ls new lock rule ps steps q) ∧
      ∀ q, admissiblePath ls new lock rule ps steps q → claim q := by
  simp only [established,options ls old new lock ps _ rule steps inc]

end Obligations.Audit.BookRevisit
