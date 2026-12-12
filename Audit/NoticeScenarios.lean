import Audit.NoticeDefences

namespace Obligations.Audit.NoticeScenarios
open ClaimTransfer ClaimTransfer.Defences NoticeDefences
open Surety (Moment)
variable {K P I : Type}

def options (t : Moment) (days : List Moment) (n : Notice K P) : List (Notice K P) :=
  if n.delivery = .unproved then
    {n with delivery := .notDelivered} ::
    ((days.filter fun d => !d.before n.sent && !t.before d).map fun d => {n with delivery := .received d})
  else [n]

def Resolution (t : Moment) (days : List Moment) (n m : Notice K P) : Prop :=
  if n.delivery = .unproved then
    m = {n with delivery := .notDelivered} ∨ ∃ d ∈ days,
      d.before n.sent = false ∧ t.before d = false ∧ m = {n with delivery := .received d}
  else m = n

theorem option_exact (t : Moment) (days : List Moment) (n m : Notice K P) :
    m ∈ options t days n ↔ Resolution t days n m := by
  unfold options Resolution
  split
  · simp [List.mem_map,List.mem_filter,and_assoc]
    exact or_congr Iff.rfl (exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl eq_comm)))
  · simp

inductive Resolves (t : Moment) (days : List Moment) :
    List (Notice K P) → List (Notice K P) → Prop where
  | nil : Resolves t days [] []
  | cons {n m ns ms} : Resolution t days n m → Resolves t days ns ms →
      Resolves t days (n::ns) (m::ms)

def scenarios (t : Moment) (days : List Moment) :
    List (Notice K P) → List (List (Notice K P))
  | [] => [[]]
  | n::ns => (options t days n).bind fun m => (scenarios t days ns).map (m :: ·)

private theorem listed {A B : Type} (xs : List A) (f : A → List B) (y : B) :
    y ∈ xs.bind f ↔ ∃ x ∈ xs, y ∈ f x := by
  induction xs with
  | nil => simp [List.bind]
  | cons a xs ih =>
    change y ∈ f a ++ xs.bind f ↔ _
    rw [ChoiceLossBook.mem_append,ih]
    simp

theorem exact (t : Moment) (days : List Moment) (ns ms : List (Notice K P)) :
    ms ∈ scenarios t days ns ↔ Resolves t days ns ms := by
  induction ns generalizing ms with
  | nil =>
    constructor
    · simp [scenarios]; intro h; subst ms; exact .nil
    · intro h; cases h; exact .head _
  | cons n ns ih =>
    rw [scenarios,listed]
    constructor
    · rintro ⟨m,hm,hms⟩
      obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp hms
      exact .cons ((option_exact ..).mp hm) ((ih _).mp ht)
    · intro h
      cases h with
      | cons choice next =>
        exact ⟨_,(option_exact ..).mpr choice,List.mem_map.mpr ⟨_,(ih _).mpr next,rfl⟩⟩

variable [DecidableEq K] [DecidableEq P] [DecidableEq I]
variable (c : Series K P I) (t : Moment) (file : Record K P) (days : List Moment)

def replaceLetters (ns : List (Notice K P)) := {c with base := {c.base with notices := ns}}

def scan :=
  (scenarios t days c.base.notices).map fun ns => (ns,assess (replaceLetters c ns) t file)

theorem scan_exact (ns : List (Notice K P)) (out : Except Problem (Result K P)) :
    (ns,out) ∈ scan c t file days ↔
      Resolves t days c.base.notices ns ∧ assess (replaceLetters c ns) t file = out := by
  simp [scan,List.mem_map,exact]
  constructor
  · rintro ⟨_,r,rfl,e⟩; exact ⟨r,e⟩
  · rintro ⟨r,e⟩; exact ⟨_,r,rfl,e⟩

theorem supported (ns : List (Notice K P)) (o : Result K P)
    (h : (ns,.ok o) ∈ scan c t file days) :
    Resolves t days c.base.notices ns ∧ Supported (replaceLetters c ns) t file o := by
  obtain ⟨r,e⟩ := (scan_exact ..).mp h
  exact ⟨r,joint _ _ _ _ e⟩

/-- Допустимые даты здесь не привязаны к заранее заданной сетке. -/
inductive Completion (cut : Moment) : List (Notice K P) → List (Notice K P) → Prop where
  | nil : Completion cut [] []
  | fixed {n ns ms} : n.delivery ≠ .unproved → Completion cut ns ms →
      Completion cut (n::ns) (n::ms)
  | missing {n ns ms} : n.delivery = .unproved → Completion cut ns ms →
      Completion cut (n::ns) ({n with delivery := .notDelivered}::ms)
  | delivered {n ns ms d} : n.delivery = .unproved → d.before n.sent = false → cut.before d = false →
      Completion cut ns ms → Completion cut (n::ns) ({n with delivery := .received d}::ms)

theorem completion (ns ms : List (Notice K P)) (h : Resolves t days ns ms) :
    Completion t ns ms := by
  induction h with
  | nil => exact .nil
  | cons r _ ih =>
    unfold Resolution at r
    split at r
    · rcases r with rfl|⟨d,_,lo,hi,rfl⟩
      · exact .missing (by assumption) ih
      · exact .delivered (by assumption) lo hi ih
    · subst_vars; exact .fixed (by assumption) ih

theorem enlarge (ns ms : List (Notice K P)) (h : Resolves t days ns ms) (d : Moment) :
    Resolves t (d::days) ns ms := by
  induction h with
  | nil => exact .nil
  | cons r _ ih =>
    refine .cons ?_ ih
    unfold Resolution at *
    split at r
    · rw [if_pos (by assumption)]
      rcases r with e|⟨x,hx,a⟩
      · exact .inl e
      · exact .inr ⟨x,.tail _ hx,a⟩
    · rw [if_neg (by assumption)]; exact r

theorem finite_support (ns ms : List (Notice K P)) (h : Completion t ns ms) :
    ∃ stamps, Resolves t stamps ns ms := by
  induction h with
  | nil => exact ⟨[],.nil⟩
  | fixed known _ ih =>
    obtain ⟨ds,r⟩ := ih
    exact ⟨ds,.cons (by simp [Resolution,known]) r⟩
  | missing unsure _ ih =>
    obtain ⟨ds,r⟩ := ih
    exact ⟨ds,.cons (by simp [Resolution,unsure]) r⟩
  | @delivered n ns ms d unsure lo hi _ ih =>
    obtain ⟨ds,r⟩ := ih
    exact ⟨d::ds,.cons (by rw [Resolution,if_pos unsure]; exact .inr ⟨d,.head _,lo,hi,rfl⟩)
      (enlarge t ds ns ms r d)⟩

theorem all_dates (ns : List (Notice K P)) (out : Except Problem (Result K P)) :
    (∃ stamps, (ns,out) ∈ scan c t file stamps) ↔
      Completion t c.base.notices ns ∧ assess (replaceLetters c ns) t file = out := by
  constructor
  · rintro ⟨ds,h⟩
    obtain ⟨r,e⟩ := (scan_exact ..).mp h
    exact ⟨completion t ds _ _ r,e⟩
  · rintro ⟨h,e⟩
    obtain ⟨ds,r⟩ := finite_support t _ _ h
    exact ⟨ds,(scan_exact ..).mpr ⟨r,e⟩⟩

end Obligations.Audit.NoticeScenarios
