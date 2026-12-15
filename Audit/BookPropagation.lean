import Audit.BookUniversalTests
namespace Obligations.Audit.BookPropagation
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
variable {I C E H R K : Type} {V : K → Type}

abbrev Domain (K : Type) (V : K → Type) := (k : K) → V k → Prop
def respects (d : Domain K V) (x : Report K V) := ∀ k v, x k = some v → d k v
def permits (x : Report K V) (k : K) (v : V k) := ∀ u, x k = some u → v = u

variable (rows : I → List (Report K V))

def supports (d : Domain K V) (k : K) (v : V k) :=
  ∀ i, ∃ x ∈ rows i, respects d x ∧ permits x k v

def round : Nat → Domain K V
  | 0 => fun _ _ => True
  | n+1 => fun k v => round n k v ∧ supports rows (round n) k v

def survives (k : K) (v : V k) := ∀ n, round rows n k v
def live := ∀ n i, ∃ x ∈ rows i, respects (round rows n) x
def fits (i : I) (o : Outcome K V) := ∃ x ∈ rows i, extendsReport o x

theorem decreases {m n : Nat} (le : m ≤ n) (k : K) (v : V k) :
    round rows n k v → round rows m k v := by
  induction le with
  | refl => exact id
  | step _ ih => exact fun h => ih h.1

theorem sound (o : Outcome K V) (h : ∀ i, fits rows i o) (k : K) :
    survives rows k (o k) := by
  intro n
  induction n generalizing k with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih k,?_⟩
    intro i
    obtain ⟨x,hit,eq⟩ := h i
    exact ⟨x,hit,fun j v hv => eq j v hv ▸ ih j,eq k⟩

theorem necessary (o : Outcome K V) (h : ∀ i, fits rows i o) : live rows := by
  intro n i
  obtain ⟨x,hit,eq⟩ := h i
  exact ⟨x,hit,fun j v hv => eq j v hv ▸ sound rows o h j n⟩

theorem persistent {X : Type} (xs : List X) (p : Nat → X → Prop)
    (down : ∀ m n, m ≤ n → ∀ x, p n x → p m x)
    (h : ∀ n, ∃ x ∈ xs, p n x) : ∃ x ∈ xs, ∀ n, p n x := by
  induction xs with
  | nil => obtain ⟨_,bad,_⟩ := h 0; cases bad
  | cons x xs ih =>
    by_cases ok : ∀ n, p n x
    · exact ⟨x,.head _,ok⟩
    obtain ⟨m,fail⟩ := Classical.not_forall.mp ok
    have tail (n) : ∃ y ∈ xs, p n y := by
      obtain ⟨y,hit,hy⟩ := h (max m n)
      rcases List.mem_cons.mp hit with rfl | mem
      · exact False.elim (fail (down m _ (Nat.le_max_left ..) _ hy))
      exact ⟨y,mem,down n _ (Nat.le_max_right ..) _ hy⟩
    obtain ⟨y,hit,hy⟩ := ih tail
    exact ⟨y,.tail _ hit,hy⟩

theorem stable (k : K) (v : V k) (h : survives rows k v) :
    supports rows (survives rows) k v := by
  intro i
  obtain ⟨x,hit,all⟩ := persistent (rows i) (fun n x => respects (round rows n) x ∧ permits x k v)
    (fun _ _ le _ ok => ⟨fun j u hu => decreases rows le j u (ok.1 j u hu),ok.2⟩)
    (fun n => (h (n+1)).2 i)
  exact ⟨x,hit,fun j u hu n => (all n).1 j u hu,(all 0).2⟩

end Obligations.Audit.BookPropagation
