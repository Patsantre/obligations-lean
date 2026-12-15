import Audit.BookPropagationFinite
namespace Obligations.Audit.BookPropagation
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
variable {I C E H R K : Type} {V : K → Type}
variable [∀ k, DecidableEq (V k)]
variable (ids : List I) (keys : List K)

def matchesAt (k : K) (v : V k) (x : Report K V) :=
  match x k with
  | none => true
  | some u => decide (v = u)

def retain (current : I → List (Report K V)) (x : Report K V) :=
  keys.all fun k => match x k with
    | none => true
    | some v => ids.all fun i => (current i).any (matchesAt k v)

variable (rows : I → List (Report K V))

def prune : Nat → I → List (Report K V)
  | 0 => rows
  | n+1 => let current := prune n; fun i => (current i).filter (retain ids keys current)

def scan := ids.all fun i => !(prune ids keys rows (bound rows ids) i).isEmpty

theorem matches_exact (k : K) (v : V k) (x : Report K V) :
    matchesAt k v x = true ↔ permits x k v := by
  cases h : x k <;> simp [matchesAt,permits,h]

theorem retain_exact (is : ∀ i, i ∈ ids) (ks : ∀ k, k ∈ keys)
    (current : I → List (Report K V)) (x : Report K V) :
    retain ids keys current x = true ↔
      ∀ k v, x k = some v → ∀ i, ∃ y ∈ current i, permits y k v := by
  unfold retain
  rw [List.all_eq_true]
  constructor
  · intro h k v hit i
    have q := h k (ks k)
    rw [hit] at q
    obtain ⟨y,mem,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp q i (is i))
    exact ⟨y,mem,(matches_exact ..).mp ok⟩
  intro h k _
  cases hit : x k with
  | none => rfl
  | some v =>
    apply List.all_eq_true.mpr
    intro i _
    obtain ⟨y,m,p⟩ := h k v hit i
    exact List.any_eq_true.mpr ⟨y,m,(matches_exact ..).mpr p⟩

theorem prune_exact (is : ∀ i, i ∈ ids) (ks : ∀ k, k ∈ keys)
    (n : Nat) (i : I) (x : Report K V) :
    x ∈ prune ids keys rows n i ↔ x ∈ rows i ∧ respects (round rows n) x := by
  induction n generalizing i x with
  | zero => exact ⟨fun m => ⟨m,fun _ _ _ => trivial⟩,And.left⟩
  | succ n ih =>
    rw [prune,List.mem_filter,retain_exact _ _ is ks,ih]
    constructor
    · rintro ⟨⟨m,ok⟩,h⟩
      refine ⟨m,fun k v e => ⟨ok k v e,?_⟩⟩
      intro j
      obtain ⟨y,my,p⟩ := h k v e j
      obtain ⟨hit,ay⟩ := (ih j y).mp my
      exact ⟨y,hit,ay,p⟩
    rintro ⟨m,h⟩
    refine ⟨⟨m,fun k v e => (h k v e).1⟩,?_⟩
    intro k v e j
    obtain ⟨y,hit,ay,p⟩ := (h k v e).2 j
    exact ⟨y,(ih j y).mpr ⟨hit,ay⟩,p⟩

end Obligations.Audit.BookPropagation
