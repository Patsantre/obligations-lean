import Audit.BookJointAmountsCommon
namespace Obligations.Audit.BookJointAmounts
open BookJointChoice
variable {E J V : Type} [DecidableEq E]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open ParagraphFields
variable {X : Type}

def cell : X ⊕ E → Type
  | .inl _ => Nat
  | .inr _ => Prop

abbrev Sheet (X E : Type) := Outcome (X ⊕ E) cell

def amt (s : Sheet X E) (x : X) : Nat := s (.inl x)
def seen (s : Sheet X E) (e : E) : Prop := s (.inr e)
def pack (n : X → Nat) (z : E → Prop) : Sheet X E
  | .inl x => n x
  | .inr e => z e

variable [DecidableEq X]

def entry (x : X) (v : Nat) (c : Content E) : Report (X ⊕ E) cell
  | .inl y => if y = x then some v else none
  | .inr e => record c e

theorem entry_exact (x : X) (v : Nat) (c : Content E) (s : Sheet X E) :
    extendsReport s (entry x v c) ↔ amt s x = v ∧ Content.Respected (seen s) c := by
  rw [← records]
  constructor
  · intro h
    exact ⟨h (.inl x) v (by simp [entry]),fun e u hit => h (.inr e) u hit⟩
  rintro ⟨eq,h⟩ (y|e) u hit
  · change Nat at u
    by_cases id : y = x
    · subst y
      simp [entry] at hit
      exact eq.trans hit
    simp [entry,id] at hit
  exact h e u hit

def requirement (x : X) (vs : List Nat) (r : Nat → List (Content E)) (s : Sheet X E) :=
  amt s x ∈ vs ∧ covers (seen s) (r (amt s x))

def fieldTests (x : X) (vs : List Nat) (r : Nat → List (Content E)) :
    FiniteCharacter.Tests (requirement x vs r) := by
  apply FiniteCharacter.single _ (vs.bind fun v => (r v).map (entry x v))
  intro s
  constructor
  · rintro ⟨m,c,h,ok⟩
    exact ⟨_,bind_mem.mpr ⟨_,m,List.mem_map.mpr ⟨c,h,rfl⟩⟩,(entry_exact ..).mpr ⟨rfl,ok⟩⟩
  rintro ⟨a,m,ok⟩
  obtain ⟨v,mv,h⟩ := bind_mem.mp m
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
  obtain ⟨rfl,yes⟩ := (entry_exact ..).mp ok
  exact ⟨mv,c,hc,yes⟩

end Obligations.Audit.BookJointAmounts
