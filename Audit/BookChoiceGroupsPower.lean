import Audit.BookChoiceGroupsActions
namespace Obligations.Audit.BookChoiceGroups
open BookRemedies ChoiceOfPerformance

abbrev Grants := List (Authority × Holder)
variable (gs : Grants) (p : Holder)

/-- Вход содержит уже признанные действующими указания. По умолчанию
выбирает должник. Коллизия не разрешается порядком ввода. -/
def persons : List Holder :=
  match gs with
  | [] => [holder none]
  | g :: rest => (g :: rest).map (fun x => holder (some x))

def satisfies :=
  (gs = [] → p = .debtor) ∧ ∀ g ∈ gs, p = g.2

def collision := ∃ g ∈ gs, ∃ h ∈ gs, g.2 ≠ h.2

theorem personExact : p ∈ persons gs ↔
    (gs = [] ∧ p = .debtor) ∨ ∃ g ∈ gs, p = g.2 := by
  cases gs with
  | nil => simp [persons,holder]
  | cons g rest => simp [persons,holder,eq_comm,or_and_right,exists_or]

theorem nonempty : ∃ h, h ∈ persons gs := by
  cases gs with
  | nil => exact ⟨.debtor,by simp [persons,holder]⟩
  | cons g gs => exact ⟨g.2,(personExact ..).mpr (.inr ⟨g,by simp,rfl⟩)⟩

theorem agrees : satisfies gs p ↔ ∀ h ∈ persons gs, p = h := by
  constructor
  · rintro ⟨d,f⟩ h m
    rcases (personExact ..).mp m with ⟨e,rfl⟩|⟨g,a,rfl⟩
    · exact d e
    exact f g a
  exact fun all => ⟨fun e => all _ ((personExact ..).mpr (.inl ⟨e,rfl⟩)),
    fun g m => all _ ((personExact ..).mpr (.inr ⟨g,m,rfl⟩))⟩

theorem conflict : collision gs ↔ ¬ ∃ h, satisfies gs h := by
  constructor
  · rintro ⟨g,a,h,b,ne⟩ ⟨p,_,ok⟩
    exact ne ((ok g a).symm.trans (ok h b))
  intro no
  cases gs with
  | nil => exact False.elim (no ⟨.debtor,fun _ => rfl,by simp⟩)
  | cons g rest =>
    apply Classical.byContradiction
    intro sound
    exact no ⟨g.2,by simp,fun h m => Classical.byContradiction fun ne =>
      sound ⟨g,by simp,h,m,ne⟩⟩

def resolve : Option Holder :=
  match persons gs with
  | [] => none
  | h :: rest => if rest.all (fun i => i == h) then some h else none

theorem resolveExact : resolve gs = some p ↔ satisfies gs p := by
  rw [agrees,resolve]
  obtain ⟨h,m⟩ := nonempty gs
  cases e : persons gs with
  | nil => rw [e] at m;cases m
  | cons x xs =>
    simp only [List.all_eq_true,beq_iff_eq]
    constructor
    · intro good
      split at good
      · cases good
        intro y a
        rcases List.mem_cons.mp a with rfl|b
        · rfl
        exact (by assumption : ∀ a ∈ xs, a = p) y b |>.symm
      contradiction
    intro all
    have eq := all x (by simp)
    subst p
    rw [if_pos (show ∀ y ∈ xs, y = x from fun y m => (all y (by simp [m])).symm)]

theorem unresolved : resolve gs = none ↔ collision gs := by
  rw [conflict]
  simp only [← resolveExact]
  cases resolve gs <;> simp

end Obligations.Audit.BookChoiceGroups
