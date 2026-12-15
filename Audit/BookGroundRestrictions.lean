import Audit.BookGroundMinimal
namespace Obligations.Audit.BookGround
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings BookCoherence
variable {I C E H K T : Type} {V : K → Type}
variable (refs : I → Reference C E) (p : Plan refs H K V)
  (tag : Assessment H Unit → K → T) (r : Profile) (scope : Assessment H Unit → Prop)
local notation "D" => data refs p
local notation "W" => World refs p T
local notation "A" => Assessment H Unit
local notation "M" => registry refs p (domain scope r)
local notation "L" => label refs p tag r
namespace Restrictions
variable (P : I → Outcome K V → Prop) (tests : ∀ i, FiniteCharacter.Tests (P i))
  (allow : ∀ k, V k → Prop)

def permitted (o : Outcome K V) := ∀ k, allow k (o k)
def permittedRow (a : Report K V) := ∀ k v, a k = some v → allow k v

def limited (i : I) (o : Outcome K V) :=
  ∀ j, ∃ a ∈ (tests i).rows j, permittedRow allow a ∧ extendsReport o a

noncomputable def limitedTests (i : I) : FiniteCharacter.Tests (limited P tests allow i) := by
  letI := Classical.propDecidable
  refine ⟨(tests i).Index,fun j => ((tests i).rows j).filter (fun a => decide (permittedRow allow a)),?_⟩
  intro o
  simp only [limited,List.mem_filter,decide_eq_true_eq,and_assoc]

theorem limit (o : Outcome K V) (ok : permitted allow o) (i : I) (h : P i o) :
    limited P tests allow i o := by
  intro j
  obtain ⟨a,m,e⟩ := ((tests i).exact _).mp h j
  exact ⟨a,m,fun k v q => (e k v q) ▸ ok k,e⟩

theorem compact (proofs : ∀ i, FiniteCharacter.Tests (P i)) :
    (∃ o, permitted allow o ∧ ∀ i, P i o) ↔
      ∀ xs : List I, ∃ o, permitted allow o ∧ ∀ i ∈ xs, P i o := by
  constructor
  · rintro ⟨o,h,f⟩ xs
    exact ⟨o,h,fun i _ => f i⟩
  intro pass
  have fin : FiniteCharacter.finiteCases (limited P proofs allow) := by
    intro xs
    obtain ⟨o,h,f⟩ := pass xs
    exact ⟨o,fun i m => limit P proofs allow o h i (f i m)⟩
  obtain ⟨w,all⟩ := (FiniteCharacter.compact _ (limitedTests P proofs allow)).mpr fin
  obtain ⟨base,ok,_⟩ := pass []
  letI := Classical.propDecidable
  let z : Outcome K V := fun k => if allow k (w k) then w k else base k
  refine ⟨z,?_,?_⟩
  · intro k
    dsimp only [z]
    split
    · assumption
    exact ok k
  intro i
  apply ((proofs i).exact _).mpr
  intro j
  obtain ⟨a,m,q,h⟩ := all i j
  refine ⟨a,m,?_⟩
  intro k v e
  simp only [z,h k v e,if_pos (q k v e)]

end Restrictions
end Obligations.Audit.BookGround
