import Audit.BookDiagnosisSample
namespace Obligations.Audit.BookDiagnosis
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
open BookCoherence (World answers)
open ParagraphReview (paragraphs covers)
open BookJointChoice (mem_cat)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
variable {I C E H K T : Type} {V : K → Type}
variable (refs : I → Reference C E) (p : Plan refs H K V)
  (tag : Assessment H Unit → K → T) (scope : Assessment H Unit → Prop)
local notation "A" => Assessment H Unit
local notation "W" => World refs p T
local notation "Req" => Subtype scope × I

variable (r : Profile)
local notation "Full" => possible refs p tag scope r
local notation "Pass" => trial refs p tag scope

def minimal (g : Group) :=
  ¬ Full g ∧ ∀ a ∈ g, ∃ w : W, ∀ q : Req, (refs q.2).number ∈ g →
    (refs q.2).number ≠ a → condition refs p tag scope r q w

theorem splitAt (a : Paragraph) (g : Group) (m : a ∈ g) :
    ∃ l u : Group, g = l ++ a :: u := by
  induction g with
  | nil => cases m
  | cons b g ih =>
    rcases List.mem_cons.mp m with rfl|h
    · exact ⟨[],g,rfl⟩
    obtain ⟨l,u,rfl⟩ := ih h
    exact ⟨b :: l,u,rfl⟩

theorem least (g : Group) (bad : ¬ Full g) :
    ∃ h, Sub h g ∧ h.length ≤ g.length ∧ minimal refs p tag scope r h := by
  suffices ∀ n : Nat, ∀ xs : Group, Sub xs g → xs.length ≤ n → ¬ Full xs →
      ∃ h, Sub h g ∧ h.length ≤ n ∧ minimal refs p tag scope r h from
    this _ g (fun _ m => m) (Nat.le_refl _) bad
  intro n
  induction n with
  | zero =>
    intro xs sub le fail
    cases xs with
    | nil => exact ⟨[],sub,le,fail,fun _ m => by cases m⟩
    | cons a xs => simp at le
  | succ n ih =>
    intro xs sub le fail
    by_cases smaller : ∃ ys : Group, Sub ys g ∧ ys.length ≤ n ∧ ¬ Full ys
    · obtain ⟨ys,h,k,b⟩ := smaller
      obtain ⟨z,e,l,x⟩ := ih ys h k b
      exact ⟨z,e,Nat.le.step l,x⟩
    refine ⟨xs,sub,le,fail,?_⟩
    intro a m
    obtain ⟨l,u,rfl⟩ := splitAt a xs m
    have sub' : Sub (l ++ u) g := by
      intro x h
      apply sub x
      rw [mem_cat,List.mem_cons]
      exact ((mem_cat ..).mp h).imp_right Or.inr
    have ok : Full (l ++ u) := by
      apply Classical.byContradiction
      intro no
      apply smaller
      exact ⟨_,sub',by simp only [List.length_append,List.length_cons] at le ⊢;omega,no⟩
    obtain ⟨w,h⟩ := ok
    refine ⟨w,?_⟩
    intro q mem ne
    apply h
    rw [mem_cat,List.mem_cons] at mem
    exact (mem_cat ..).mpr (mem.imp_right (fun t => t.resolve_left ne))

theorem obstruction (g : Group) :
    ¬ Full g ↔ ∃ h, Sub h g ∧ minimal refs p tag scope r h := by
  constructor
  · intro fail
    obtain ⟨h,k,_,b⟩ := least refs p tag scope r g fail
    exact ⟨h,k,b⟩
  · rintro ⟨h,k,b⟩ pass
    exact b.1 (weaken refs p tag scope r k pass)

theorem indispensable (xs : List (Req)) (ok : faithful refs p tag scope xs)
    (g : Group) (bad : minimal refs p tag scope r g) (a : Paragraph) (m : a ∈ g) :
    ∃ w : W, (∀ q : Req, (refs q.2).number ∈ g → (refs q.2).number ≠ a →
      condition refs p tag scope r q w) ∧
      ∃ q ∈ xs, (refs q.2).number = a ∧ ¬ condition refs p tag scope r q w := by
  obtain ⟨w,f⟩ := bad.2 a m
  refine ⟨w,f,?_⟩
  apply Classical.byContradiction
  intro no
  apply bad.1
  apply (ok r g).mp
  refine ⟨w,?_⟩
  intro q mem hit
  by_cases eq : (refs q.2).number = a
  · exact Classical.byContradiction (fun h => no ⟨q,mem,eq,h⟩)
  · exact f q hit eq

theorem diagnosis105 (inh : ∃ b, scope b) :
    ¬ BookGround.certified refs p tag r scope ↔
      ∃ g, g.length ≤ 105 ∧ minimal refs p tag scope r g := by
  rw [← all105 refs p tag scope r inh]
  constructor
  · intro fail
    obtain ⟨h,_,le,bad⟩ := least refs p tag scope r paragraphs fail
    exact ⟨h,le,bad⟩
  · rintro ⟨h,_,bad⟩ good
    exact bad.1 (weaken refs p tag scope r (fun _ _ => covers _) good)

end Obligations.Audit.BookDiagnosis
