import Audit.BookReviewJoint
import Audit.BookElectionCourt

namespace Obligations.Audit.BookReview
open ChoiceTiming ChoiceOfPerformance PerformanceTerm ChoiceCalendarOrder Consistency BookElection

variable {P : Type} (f : File P)
local instance canSelect : DecidablePred (options f).available :=
  fun p => inferInstanceAs (Decidable (p = (pair f).main ∨ p = (pair f).substitute))

def request : Event (Content Act) := ⟨.notice .creditor (.received f.requested),(pair f).substitute⟩
def picked : Election (options f) :=
  ⟨(pair f).substitute,f.requested,.deadlineMissed,.creditorDemands,chosen f⟩

theorem effective (day : Nat) (after : f.requested ≤ day) :
    (request f).election (options f) (limit f) {} f.formed day = some (picked f) := by
  have allowed : (options f).available (pair f).substitute := Or.inr rfl
  have start := Nat.le_trans f.ordered (Nat.le_of_lt f.missed)
  simp [request,Event.election,Form.day,UnilateralExercise.Delivery.day,start,after,
    allowed,successor,bind,Option.bind,guard,pure,picked]
  exact ⟨rfl,rfl⟩

theorem stable (day : Nat) (rows : List (Event (Content Act))) (after : f.requested ≤ day)
    (included : request f ∈ rows)
    (order : ∀ v ∈ rows, v ≠ request f → ∀ e,
      v.election (options f) (limit f) {} f.formed day = some e → f.requested < e.day) (x : Pick (Content Act)) :
    x ∈ picks (options f) (limit f) {} f.formed day rows ↔ x = some (f.requested,(pair f).substitute) := by
  have yes : recorded (options f) (limit f) {} f.formed day rows (picked f) :=
    ⟨request f,included,effective f day after⟩
  have either (e) (m : recorded (options f) (limit f) {} f.formed day rows e) :
      e = picked f ∨ f.requested < e.day := by
    obtain ⟨v,h,ok⟩ := m
    by_cases same : v = request f
    · subst v; exact Or.inl (Option.some.inj (ok.symm.trans (effective f day after)))
    exact Or.inr (order v h same e ok)
  constructor
  · intro mem
    rcases x with _|⟨d,p⟩
    · exact False.elim ((picks_none ..).mp mem _ yes)
    obtain ⟨e,early,rfl,rfl⟩ := (picks_some ..).mp mem
    rcases either e early.1 with rfl|late
    · rfl
    · exact False.elim (Nat.not_lt_of_le (early.2 _ yes) late)
  · rintro rfl
    refine (picks_some ..).mpr ⟨picked f,⟨yes,?_⟩,rfl,rfl⟩
    intro e m
    rcases either e m with rfl|late
    · exact Nat.le_refl _
    · exact Nat.le_of_lt late

theorem file_joint (day : Nat) (after : f.requested ≤ day)
    (rows : List (Event (Content Act))) (included : request f ∈ rows)
    (order : ∀ v ∈ rows, v ≠ request f → ∀ e,
      v.election (options f) (limit f) {} f.formed day = some e → f.requested < e.day) :
    alternativeLaw f (pair f).substitute ∧
    ∀ x, x ∈ picks (options f) (limit f) {} f.formed day rows ↔
      x = some (f.requested,(pair f).substitute) :=
  ⟨fixes f _ (Or.inr rfl),stable f day rows after included order⟩

end Obligations.Audit.BookReview
