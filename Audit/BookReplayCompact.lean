import Audit.BookReplayPicks
namespace Obligations.Audit.BookFill.Identity
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
variable {Id Party I : Type} [DecidableEq Id] [DecidableEq Party] {r : Profile}
variable (cases : I → Case Id Party r)
local notation "P" => fun i => planOf (cases i)
local notation "Base" => unified cases (links cases) (consistentFacts cases)
variable (tie : I → I → Topic → Prop)

open ParagraphFields
abbrev Chart (I : Type) := Outcome I (fun _ => Picks)
abbrev Line (I : Type) := ParagraphFields.Report I (fun _ => Picks)

def pairOK (ij : I × I) (x : Chart I) :=
  x ij.1 ∈ menu (cases ij.1) ∧ x ij.2 ∈ menu (cases ij.2) ∧
  ∀ k, linkedTopic cases tie ij.1 ij.2 k → x ij.1 k = x ij.2 k

noncomputable def pairTests (ij : I × I) : FiniteCharacter.Tests (pairOK cases tie ij) := by
  let i := ij.1
  let j := ij.2
  let _ : DecidableEq I := Classical.typeDecidableEq _
  let good := fun (x y : Picks) => (i = j → x = y) ∧
    ∀ k, linkedTopic cases tie i j k → x k = y k
  let row := fun (x y : Picks) => (fun t => if t = i then some x else
    if t = j then some y else none : Line I)
  let opts := fun x => (menu (cases j)).filter (fun y => @decide (good x y) (Classical.propDecidable _))
  apply FiniteCharacter.single _ ((menu (cases i)).bind fun x => (opts x).map (row x))
  intro o
  constructor
  · rintro ⟨left,right,ok⟩
    refine ⟨row (o i) (o j),(member_bind ..).mpr ⟨o i,left,List.mem_map.mpr ⟨o j,?_,rfl⟩⟩,?_⟩
    · exact List.mem_filter.mpr ⟨right,@decide_eq_true _ (Classical.propDecidable _) (show good (o i) (o j) from ⟨congrArg o,ok⟩)⟩
    intro t v e
    simp only [row] at e
    split at e
    · next eq => exact (congrArg o eq).trans (Option.some.inj e)
    split at e
    · next eq => exact (congrArg o eq).trans (Option.some.inj e)
    contradiction
  rintro ⟨line,mem,ext⟩
  obtain ⟨x,hx,mem⟩ := (member_bind ..).mp mem
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
  have ok : good x y := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hy).2
  have left : o i = x := ext i x (if_pos rfl)
  have right : o j = y := by
    by_cases same : j = i
    · exact (congrArg o same).trans (left.trans (ok.1 same.symm))
    exact ext j y (by simp only [row,if_neg same,if_true])
  change o i ∈ _ ∧ o j ∈ _ ∧ ∀ k, _ → o i k = o j k
  rw [left,right]
  exact ⟨hx,(List.mem_filter.mp hy).1,ok.2⟩

def finiteSelections :=
  ∀ ids : List I, ∃ x : I → Picks, (∀ i ∈ ids, x i ∈ menu (cases i)) ∧
    ∀ i ∈ ids, ∀ j ∈ ids, ∀ k, linkedTopic cases tie i j k → x i k = x j k

theorem finite_iff : (∃ x, compatiblePicks cases tie x) ↔ finiteSelections cases tie := by
  constructor
  · rintro ⟨x,ok,same⟩ ids
    exact ⟨x,fun i _ => ok i,fun i _ j _ => same i j⟩
  intro finite
  have pass : FiniteCharacter.finiteCases (pairOK cases tie) := by
    intro pairs
    obtain ⟨x,mem,ok⟩ := finite (pairs.map Prod.fst ++ pairs.map Prod.snd)
    refine ⟨x,?_⟩
    intro p hp
    have left := List.mem_append_of_mem_left (pairs.map Prod.snd) (List.mem_map.mpr ⟨p,hp,rfl⟩ : p.1 ∈ pairs.map Prod.fst)
    have right := List.mem_append_of_mem_right (pairs.map Prod.fst) (List.mem_map.mpr ⟨p,hp,rfl⟩ : p.2 ∈ pairs.map Prod.snd)
    exact ⟨mem _ left,mem _ right,ok _ left _ right⟩
  obtain ⟨x,all⟩ := (FiniteCharacter.compact _ (pairTests cases tie)).mpr pass
  exact ⟨x,fun i => (all (i,i)).1,fun i j => (all (i,j)).2.2⟩

theorem finite105 (compatible : consistentFacts cases (fun _ => [])) :
    JointlyRealizable (together105 cases tie) ↔ finiteSelections cases tie :=
  (choices_exact cases tie compatible).trans (finite_iff cases tie)

end Obligations.Audit.BookFill.Identity
