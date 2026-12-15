import Audit.BookEliminateReports
namespace Obligations.Audit.BookEliminate
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open BookBasis
variable {K : Type} {V : K → Type}
local notation "Row" => List (Report K V)

variable {J : Type} (P : J → Outcome K V → Prop) (ts : ∀ j, FiniteCharacter.Tests (P j))
set_option quotPrecheck false
local notation "Index" => Sigma (fun j => (ts j).Index)

def variants (q : Index) := (ts q.1).rows q.2

def fulfills (o : Outcome K V) (q : Index) :=
  ∃ x ∈ variants P ts q, extendsReport o x

theorem family :
    (∃ o, ∀ j, P j o) ↔ ∀ qs : List (Index), joint (qs.map (variants P ts)) := by
  have eq (o) : (∀ j, P j o) ↔ ∀ q, fulfills P ts o q := by
    constructor
    · exact fun h q => ((ts q.1).exact o).mp (h q.1) q.2
    exact fun h j => ((ts j).exact o).mpr (fun u => h ⟨j,u⟩)
  have cv := FiniteCharacter.compact (fun q o => fulfills P ts o q)
    (fun q => FiniteCharacter.single _ (variants P ts q) (fun _ => Iff.rfl))
  rw [exists_congr eq,cv,FiniteCharacter.finiteCases]
  apply forall_congr'
  intro qs
  constructor
  · rintro ⟨o,h⟩
    refine ⟨o,?_⟩
    intro r m
    obtain ⟨q,b,rfl⟩ := List.mem_map.mp m
    exact h _ b
  rintro ⟨o,h⟩
  exact ⟨o,fun q b => h _ (List.mem_map.mpr ⟨q,b,rfl⟩)⟩

variable [∀ k, DecidableEq (V k)]

theorem family_exact :
    (∃ o, ∀ j, P j o) ↔ Nonempty (Outcome K V) ∧
      ∀ qs : List (Index), ∀ ks, inspect ks (qs.map (variants P ts)) = true := by
  rw [family]
  constructor
  · intro h
    exact ⟨⟨(h []).choose⟩,fun qs ks => necessary ks _ (h qs)⟩
  rintro ⟨o,h⟩ qs
  exact (all_tests _).mpr ⟨o,h qs⟩

def represents (qs : List (Index)) :=
  ∀ q : Index, ∃ u ∈ qs, ∀ x ∈ variants P ts u, ∃ y ∈ variants P ts q,
    ∀ k v, y k = some v → x k = some v

theorem finite_cover (qs : List (Index)) (rep : represents P ts qs)
    (ks : List K) (enough : detects ((qs.map (variants P ts)).bind id) ks) :
    (∃ o, ∀ j, P j o) ↔ Nonempty (Outcome K V) ∧ inspect ks (qs.map (variants P ts)) = true := by
  constructor
  · intro h
    have ok := (family_exact P ts).mp h
    exact ⟨ok.1,ok.2 qs ks⟩
  rintro ⟨full,a⟩
  obtain ⟨o,h⟩ := sufficient _ _ full enough a
  refine ⟨o,fun j => ((ts j).exact _).mpr ?_⟩
  intro i
  obtain ⟨u,m,g⟩ := rep ⟨j,i⟩
  obtain ⟨x,b,e⟩ := h _ (List.mem_map.mpr ⟨u,m,rfl⟩)
  obtain ⟨y,w,c⟩ := g x b
  exact ⟨y,w,fun k v d => e k v (c k v d)⟩

theorem obstruction (full : Nonempty (Outcome K V)) :
    (¬ ∃ o, ∀ j, P j o) ↔ ∃ qs : List (Index), ∃ ks : List K,
      let rows := qs.map (variants P ts)
      let n := (rows.bind id).length
      ks.length ≤ n*n ∧ detects (rows.bind id) ks ∧ inspect ks rows = false := by
  constructor
  · intro no
    have bad : ∃ qs : List (Index), ¬joint (qs.map (variants P ts)) := by
      apply Classical.byContradiction
      intro h
      exact no ((family P ts).mpr (fun qs => Classical.byContradiction fun f => h ⟨qs,f⟩))
    obtain ⟨qs,f⟩ := bad
    obtain ⟨ks,le,d⟩ := finiteKeys ((qs.map (variants P ts)).bind id)
    exact ⟨qs,ks,le,d,Bool.eq_false_iff.mpr (fun a => f (sufficient _ _ full d a))⟩
  rintro ⟨qs,ks,_,_,bad⟩ ok
  have a := (family_exact P ts).mp ok |>.2 qs ks
  rw [a] at bad
  contradiction

end Obligations.Audit.BookEliminate
