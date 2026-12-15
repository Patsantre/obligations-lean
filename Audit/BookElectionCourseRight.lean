import Audit.BookElectionCourseClock
namespace Obligations.Audit.BookElectionCourse
open BookSlot BookStart ChoiceTiming ChoiceOfPerformance Consistency
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
open PerformanceTerm

theorem openDay (n : Nat) : Calendar.lastDay {} n = n := by
  obtain ⟨low,_,early⟩ := Calendar.firstOpenAtOrAfter {} n
  by_cases lt : n < Calendar.lastDay {} n
  · have bad := early n (Nat.le_refl _) lt
    contradiction
  omega

variable (h : Holder) (c : Course) (rs : Rows)
def right (f : Form) (d : Nat) : Prop :=
  if d ≤ c.due then f.actor = h else succeeds h f

theorem authorized (f : Form) (p : Bool) (d : Nat) (known : f.day = some d)
    (formed : c.formed ≤ d) (last : Nat) (le : d ≤ last) :
    (∃ e, (Event.mk f p).election (terms h) (limit h c) {} c.formed last = some e) ↔
    right h c f d := by
  have phase : (limit h c).phase {} d =
      if c.due < d then Phase.successor else Phase.originalHolder := by
    change (if Calendar.lastDay {} c.due < d then Phase.successor else Phase.originalHolder) = _
    rw [openDay]
  by_cases early : d ≤ c.due
  · rw [on_time _ _ _ _ _ _ _ _ known formed le (phase.trans (if_neg (Nat.not_lt_of_ge early))),
      right,if_pos early]
    exact and_iff_right trivial
  rw [after_deadline _ _ _ _ _ _ _ _ known formed le (phase.trans (if_pos (by omega))),
    right,if_neg early]
  exact and_iff_right trivial

def eligible (v : Row Bool) :=
  ∃ d, v.event.form.day = some d ∧ c.formed ≤ d ∧ right h c v.event.form d

theorem enters (v : Row Bool) (m : v ∈ rs) :
    eligible h c v ↔
    ∃ e, v.event.election (terms h) (limit h c) {} c.formed (finalDay rs) = some e := by
  constructor
  · rintro ⟨d,k,a,r⟩
    have b := bound rs v m
    rw [k] at b
    exact (authorized h c v.event.form v.event.selected d k a _ b).mpr r
  rintro ⟨e,k⟩
  obtain ⟨date,a,b,_⟩ := at_date _ _ _ _ _ _ _ k
  exact ⟨_,date,a,(authorized h c v.event.form v.event.selected _ date a _ b).mp ⟨e,k⟩⟩

theorem idle (h : Holder) (c : Course) (rs : Rows) :
    (∀ v ∈ rs, ¬ eligible h c v) ↔ answers (full h c rs) = [] := by
  have empty : answers (full h c rs) = [] ↔ full h c rs = [] := by
    rw [← empty_iff]
    unfold answers
    cases winners (full h c rs) <;> simp
  rw [empty]
  constructor
  · intro none
    cases k : full h c rs with
    | nil => rfl
    | cons x xs =>
      have m : x ∈ full h c rs := by rw [k];simp
      obtain ⟨v,n,e,_⟩ := (valid_iff ..).mp m
      exact False.elim (none v n ((enters h c rs v n).mpr ⟨_,e⟩))
  intro k v m yes
  obtain ⟨e,u⟩ := (enters h c rs v m).mp yes
  have mem : (⟨v.span,e⟩ : Entry (terms h)) ∈ full h c rs :=
    (valid_iff ..).mpr ⟨v,m,u,rfl⟩
  rw [k] at mem
  contradiction

end Obligations.Audit.BookElectionCourse
