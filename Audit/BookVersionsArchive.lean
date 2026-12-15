import Audit.BookVersionsUniverse
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin
open BookBankGap (result lo hi)
variable (src : I → Source P r)
local notation "Docs" => inputs src
local notation "Books" => books src
local notation "Ties" => ties src
local notation "Linked" => linkedTopic (books src) (ties src)


open Events
variable {a : Archive P} (ds : I → Trial a r)

theorem from_joint (h : Events.joint src) : JointlyRealizable (combined src) :=
  (simultaneous_revisions src).mpr
    (((linked105 src (links (books src)) (historiesFrom (books src))
      ⟨_,Events.empty _⟩).mp h).1)

theorem all_trials (f : Policy P) :
    JointlyRealizable (combined (applyPolicy ds f)) :=
  from_joint _ (Events.all_choices ds f)

theorem extend_trial (i : I) (x : Option Nat) :
    (∃ f, JointlyRealizable (combined (applyPolicy ds f)) ∧
      (applyPolicy ds f i).penalty = x) ↔ BookSanctions.allowed (ds i).q x := by
  rw [← exact_at ds i x]
  constructor
  · rintro ⟨f,_,eq⟩
    exact ⟨f,Events.all_choices ds f,eq⟩
  rintro ⟨f,_,eq⟩
  exact ⟨f,all_trials ds f,eq⟩

end Obligations.Audit.BookFill.Versions
