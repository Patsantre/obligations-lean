import Audit.BookReliefJoint
namespace Obligations.Audit.BookRelief
open BookElection ChoiceTiming Consistency Composition ChoiceCalendarOrder
variable {P : Type} (f : File P)
local instance journalSelect : DecidablePred (options f).available :=
  fun p => inferInstanceAs (Decidable (p = (pair f).main ∨ p = (pair f).substitute))
variable (j : Journal f)

def effective (e : Election (options f)) :=
  recorded (options f) (limit f) {} f.formed f.requested j.rows e

def timely :=
  (∃ e, effective f j e ∧ e.day = f.requested) ∧
  ∀ e, effective f j e → f.requested ≤ e.day

theorem available (e : Election (options f)) : ∃ s, e.selected = subject f s := by
  obtain ⟨p,d,stage,who,law⟩ := e
  have allowed : (options f).available p := by cases law <;> assumption
  rcases allowed with main|sub
  · exact ⟨.cash,main⟩
  · exact ⟨.work,sub⟩

theorem first_iff : (∃ s, candidate f j s) ↔ timely f j := by
  constructor
  · rintro ⟨s,w⟩
    obtain ⟨e,early,day,_⟩ := (BookReview.picks_some ..).mp w.1
    exact ⟨⟨e,early.1,day⟩,day ▸ early.2⟩
  · rintro ⟨⟨q,mem,date⟩,lower⟩
    cases chosen : electionAsOf (options f) (limit f) {} f.formed f.requested j.rows with
    | none => exact False.elim ((no_election_iff ..).mp chosen q mem)
    | some e =>
      have early := chosen_first _ _ _ _ _ _ _ chosen
      have eq := Nat.le_antisymm (Nat.le_trans (early.2 q mem) (Nat.le_of_eq date)) (lower _ early.1)
      obtain ⟨s,sel⟩ := available f e
      exact ⟨s,(BookReview.picks_some ..).mpr ⟨e,early,eq,sel⟩,
        fun _ => by simp [BookReview.value,chosen,eq,sel]⟩

theorem unordered (seq : j.ordered = false) (s : Branch) :
    candidate f j s ↔ timely f j ∧
      ∃ e, effective f j e ∧ e.day = f.requested ∧ e.selected = subject f s := by
  constructor
  · intro w
    obtain ⟨e,first,d,p⟩ := (BookReview.picks_some ..).mp w.1
    exact ⟨(first_iff ..).mp ⟨s,w⟩,e,first.1,d,p⟩
  · rintro ⟨ok,e,mem,date,sel⟩
    exact ⟨(BookReview.picks_some ..).mpr ⟨e,⟨mem,by rw [date]; exact ok.2⟩,date,sel⟩,
      by simp [seq]⟩

end Obligations.Audit.BookRelief
