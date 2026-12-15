import Audit.BookProjectionActive
namespace Obligations.Audit.BookProjection
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings BookBasis
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {K : Type} {V : K → Type}

variable [∀ k, DecidableEq (V k)]
def patterns (keys : List K) (data : List (List (Report K V))) :=
  (search keys data).map join

def describes (ps : List (Report K V)) (o : Outcome K V) :=
  ∃ f ∈ ps, extendsReport o f

theorem patterns_exact (keys : List K) (data : List (List (Report K V)))
    (cover : detects (data.bind id) keys) (o : Outcome K V) :
    describes (patterns keys data) o ↔ ∀ row ∈ data, ∃ f ∈ row, extendsReport o f := by
  constructor
  · rintro ⟨p,m,h⟩ row b
    obtain ⟨xs,found,rfl⟩ := List.mem_map.mp m
    have g := BookBasis.sound keys _ cover data (fun a w _ e =>
      BookJointChoice.bind_mem.mpr ⟨a,w,e⟩) xs found
    obtain ⟨f,u,v⟩ := g.1 row b
    exact ⟨f,u,(joint xs g.2.2 o).mp h f v⟩
  intro ok
  obtain ⟨xs,m,h⟩ := BookBasis.complete keys data o ok
  exact ⟨_,List.mem_map.mpr ⟨xs,m,rfl⟩,(joint xs (noClash o xs h) o).mpr h⟩

variable (ps : List (Report K V))
def values (k : K) := ps.map fun f => f k

theorem value_exact (full : Nonempty (Outcome K V)) (k : K) (v : V k) :
    (∃ o, describes ps o ∧ o k = v) ↔ none ∈ values ps k ∨ some v ∈ values ps k := by
  constructor
  · rintro ⟨o,⟨f,m,h⟩,rfl⟩
    cases e : f k with
    | none => exact .inl (List.mem_map.mpr ⟨f,m,e⟩)
    | some y => exact .inr (List.mem_map.mpr ⟨f,m,e.trans (congrArg some (h k y e).symm)⟩)
  letI := Classical.typeDecidableEq K
  obtain ⟨base⟩ := full
  let seed : Outcome K V := fun j => if eq : k = j then eq ▸ v else base j
  have atKey : seed k = v := by simp [seed]
  rintro (m | m) <;> obtain ⟨f,b,e⟩ := List.mem_map.mp m <;>
    exact ⟨fill f seed,⟨f,b,extends_fill f seed⟩,by simp [fill,e,atKey]⟩

theorem nonempty_exact (full : Nonempty (Outcome K V)) :
    (∃ o, describes ps o) ↔ ps ≠ [] := by
  constructor
  · rintro ⟨_,_,m,_⟩ e
    rw [e] at m
    cases m
  intro ne
  obtain ⟨seed⟩ := full
  cases ps with
  | nil => contradiction
  | cons f _ => exact ⟨_,f,.head _,extends_fill f seed⟩

end Obligations.Audit.BookProjection
