import Audit.BookForestArchive
namespace Obligations.Audit.BookForest
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
variable {Q K : Type} {V : K → Type}
variable (f : Forest Q) (P : Q → (∀ k, V k) → Prop) (uses : Q → K → Prop)
local notation "O" => Outcome K V

variable (rows : Q → List (Outcome K V)) (children : Q → List Q)
  (cmp : Q → Q → Outcome K V → Outcome K V → Bool)
def table (i : Q) (x : O) := ∃ y ∈ rows i, agrees (V := V) uses i i x y
local notation "Data" => table (V := V) uses rows

def prune : Nat → Q → List (O)
  | 0,i => rows i
  | n+1,i => (rows i).filter fun x => (children i).all fun j =>
    (prune n j).any fun y => cmp i j x y

def branching := ∀ i j, j ∈ children i ↔ f.parent j = i ∧ j ≠ i
def compares := ∀ i j x y, cmp i j x y = true ↔ agrees (V := V) uses i j x y
local notation "Out" => prune (V := V) rows children cmp

theorem tableLocal : localRule (V := V) (Data) uses := by
  rintro i x y ⟨z,m,h⟩ eq
  exact ⟨z,m,fun k e a => (eq k e).symm.trans (h k e a)⟩

theorem filtered (branch : branching f children) (exactCmp : compares (V := V) uses cmp)
    (n : Nat) (i : Q) (x : O) :
    keep (V := V) f (Data) uses n i x ↔ ∃ y ∈ Out n i, agrees (V := V) uses i i x y := by
  induction n generalizing i x with
  | zero => rfl
  | succ n ih =>
    unfold branching at branch
    unfold compares at exactCmp
    simp only [prune,List.mem_filter,List.all_eq_true,List.any_eq_true,exactCmp,branch]
    constructor
    · rintro ⟨⟨y,m,e⟩,go⟩
      refine ⟨y,⟨m,?_⟩,e⟩
      rintro j ⟨a,b⟩
      obtain ⟨z,ok,g⟩ := go j a b
      obtain ⟨u,l,h⟩ := (ih j z).mp ok
      exact ⟨u,l,fun k s t => (e k s s).symm.trans ((g k s t).trans (h k t t))⟩
    rintro ⟨y,⟨m,go⟩,e⟩
    refine ⟨⟨y,m,e⟩,?_⟩
    intro j a b
    obtain ⟨z,l,h⟩ := go j ⟨a,b⟩
    exact ⟨z,(ih j z).mpr ⟨z,l,fun _ _ _ => rfl⟩,fun k s t => (e k s s).trans (h k s t)⟩

def accepted (rs : List Q) (n : Nat) := rs.all fun i => !(Out n i).isEmpty

theorem accepted_iff (branch : branching f children) (exactCmp : compares (V := V) uses cmp)
    (rs : List Q) (full : ∀ i, i ∈ rs ↔ f.parent i = i) (n : Nat) :
    accepted (V := V) rows children cmp rs n = true ↔ roots (V := V) f (Data) uses n := by
  simp only [accepted,List.all_eq_true,full,Bool.not_eq_true]
  constructor
  · intro h i e
    have someRow : ∃ y, y ∈ Out n i := by
      specialize h i e
      cases t : Out n i with
      | nil => rw [t] at h;cases h
      | cons y l => exact ⟨y,.head _⟩
    obtain ⟨y,m⟩ := someRow
    exact ⟨y,(filtered f uses rows children cmp branch exactCmp n i y).mpr ⟨y,m,fun _ _ _ => rfl⟩⟩
  intro h i e
  obtain ⟨x,hx⟩ := h i e
  obtain ⟨y,m,_⟩ := (filtered f uses rows children cmp branch exactCmp n i x).mp hx
  cases t : Out n i with
  | nil => rw [t] at m;cases m
  | cons => rfl

end Obligations.Audit.BookForest
