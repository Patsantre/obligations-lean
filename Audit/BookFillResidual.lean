import Audit.BookFillTitleScope
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
variable {Id Party X : Type} {V : X → Type}
variable (terms : Terms) (xs : Lawsuits Id Party) (r : Profile)
variable (s : Supply Id Party V afterTitle)

def bank20 : Paragraph := ⟨.security,19⟩
def bank22 : Paragraph := ⟨.security,21⟩

theorem need20 : afterTitle bank20 := (titles_exact _).mp rfl
theorem need22 : afterTitle bank22 := (titles_exact _).mp rfl
theorem root20 : bank20 ∈ roots := leader_root bank20
theorem root22 : bank22 ∈ roots := leader_root bank22

theorem residual_cases (j : Paragraph) (h : afterTitle j) :
    LocalVariants.fixed j = true ∨ j = bank20 ∨ j = bank22 := by
  let code : Paragraph → Bool
    | ⟨.security,⟨19,_⟩⟩ | ⟨.security,⟨21,_⟩⟩ => true
    | _ => false
  have check : ParagraphReview.paragraphs.all
      (fun i => !afterTitles i || LocalVariants.fixed i || code i) = true := rfl
  have test := List.all_eq_true.mp check j (ParagraphReview.covers _)
  simp only [(titles_exact j).mpr h,Bool.not_true,Bool.false_or,Bool.or_eq_true] at test
  rcases test with yes|yes
  · exact .inl yes
  dsimp [code] at yes
  split at yes
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
  · contradiction

theorem count_residual :
    (roots.filter fun j => afterTitles j && LocalVariants.fixed j).length = 57 ∧
    (roots.filter fun j => afterTitles j && !LocalVariants.fixed j).length = 2 := ⟨rfl,rfl⟩

abbrev Sheet (V : X → Type) := ParagraphFields.Report (Key ⊕ X) (Value V)
def emits {j : Paragraph} (i : Item Id Party V j) (sheet : Sheet V) :=
  ∃ x, Witness (instanceAt j i.src.args).model (input i terms xs r) x ∧ i.src.report x = sheet

theorem emits_fixed {j : Paragraph} (i : Item Id Party V j)
    (ok : ready i terms xs r) (fixed : LocalVariants.fixed j = true)
    {a b : Sheet V} (ha : emits terms xs r i a) (hb : emits terms xs r i b) : a = b := by
  obtain ⟨x,w,rfl⟩ := ha
  obtain ⟨y,v,rfl⟩ := hb
  exact ok.2 x y w v (LocalVariants.fixed_same j fixed _ _ _ _ ok.1 w v)

theorem finite_emits {j : Paragraph} (i : Item Id Party V j) (ok : ready i terms xs r) :
    ∃ options : List (Sheet V), ∀ report, report ∈ options ↔ emits terms xs r i report := by
  obtain ⟨ys,cover⟩ := LocalVariants.bounded j i.src.args (input i terms xs r) ok.1
  letI := Classical.propDecidable
  refine ⟨(ys.filter fun y => decide (Witness (instanceAt j i.src.args).model
    (input i terms xs r) y)).map i.src.report,?_⟩
  intro report
  simp only [List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨y,⟨_,v⟩,eq⟩
    exact ⟨y,v,eq⟩
  rintro ⟨x,w,rfl⟩
  obtain ⟨y,mem,same,v⟩ := cover x w
  exact ⟨y,⟨mem,v⟩,(ok.2 x y w v same).symm⟩

end Obligations.Audit.BookFill
