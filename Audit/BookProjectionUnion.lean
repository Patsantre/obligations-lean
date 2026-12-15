import Audit.BookLedgerTests
namespace Obligations.Audit.BookProjection
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings BookBasis
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {K : Type} {V : K → Type}

def join : List (Report K V) → Report K V
  | [] => fun _ => none
  | f::fs => fun k => match f k with | some v => some v | none => join fs k

theorem written (fs : List (Report K V)) (ok : coherent fs) (k : K) (v : V k) :
    join fs k = some v ↔ ∃ f ∈ fs, f k = some v := by
  induction fs with
  | nil => simp [join]
  | cons f fs ih =>
    have sub : coherent fs := fun x m y n => ok x (.tail _ m) y (.tail _ n)
    simp only [join]
    cases e : f k with
    | none =>
      constructor
      · intro h
        obtain ⟨g,m,t⟩ := (ih sub).mp h
        exact ⟨g,.tail _ m,t⟩
      rintro ⟨g,m,t⟩
      rcases List.mem_cons.mp m with rfl|b
      · rw [t] at e; contradiction
      exact (ih sub).mpr ⟨g,b,t⟩
    | some u =>
      change some u = some v ↔ ∃ g ∈ f::fs, g k = some v
      constructor
      · rintro h
        exact ⟨f,.head _,e.trans h⟩
      rintro ⟨g,m,t⟩
      exact congrArg some (Classical.byContradiction fun ne => ok f (.head _) g m k ⟨u,v,e,t,ne⟩)

theorem joint (fs : List (Report K V)) (ok : coherent fs) (o : Outcome K V) :
    extendsReport o (join fs) ↔ ∀ f ∈ fs, extendsReport o f := by
  constructor
  · exact fun h f m k v e => h k v ((written fs ok k v).mpr ⟨f,m,e⟩)
  intro h k v e
  obtain ⟨f,m,t⟩ := (written fs ok k v).mp e
  exact h f m k v t

def fill (f : Report K V) (base : Outcome K V) : Outcome K V :=
  fun k => (f k).getD (base k)

theorem extends_fill (f : Report K V) (base : Outcome K V) :
    extendsReport (fill f base) f := by
  intro k v h
  simp [fill,h]

theorem fill_eq (f : Report K V) (o : Outcome K V) :
    fill f o = o ↔ extendsReport o f := by
  constructor
  · intro e
    exact e ▸ extends_fill f o
  intro h
  funext k
  cases e : f k with
  | none => simp [fill,e]
  | some v => simp [fill,e,h k v e]

end Obligations.Audit.BookProjection
