import Audit.BookFillPluralIncome
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open BookCoDebtors BookLodging PluralObligation
variable {P : Type} [DecidableEq P] {price : BookDeposit.Ledger P}
variable (w : GroupFile price) (t : BookReadings.Terms) (r : Profile)
local notation "XG" => w.group
local notation "O" => BookDeposit.totals price
local notation "J" => groupBlock w
local notation "I" => groupSource w

theorem group_left (i : GroupKey) : pathLeft (groupRoot i) = true := by cases i <;> rfl

def groupApart : Split (successionBlock P) (groupBlock w) :=
  ⟨fun i j eq => ((pathLeft_exact P _).mp (group_left j)).2 ⟨i,eq⟩⟩

def pluralBlock := combine (successionBlock P) (groupBlock w) (groupApart w)

def pluralRows : List (Paragraph × Unit) :=
  [(⟨.notion,0⟩,()),(⟨.notion,2⟩,()),(⟨.performance,17⟩,()),(⟨.performance,18⟩,()),
   (⟨.performance,19⟩,()),(⟨.performance,20⟩,()),(⟨.performance,21⟩,()),(⟨.performance,22⟩,()),
   (⟨.performance,23⟩,())]

theorem plural_cover (j : Paragraph × Unit) (h : j ∈ pluralRows ++ pathAdded) :
    missing j.1 ∧ ∃ i, leader j.1 = (pluralBlock w).root i := by
  rcases (ChoiceLossBook.mem_append ..).mp h with fresh|prior
  · simp [pluralRows] at fresh
    rcases fresh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨rfl,.inr .personal,rfl⟩
    · exact ⟨rfl,.inr .personal,rfl⟩
    · exact ⟨rfl,.inr .shares,rfl⟩
    · exact ⟨rfl,.inr .joint,rfl⟩
    · exact ⟨rfl,.inr .joint,rfl⟩
    · exact ⟨rfl,.inr .joint,rfl⟩
    · exact ⟨rfl,.inr .recourse,rfl⟩
    · exact ⟨rfl,.inr .competing,rfl⟩
    · exact ⟨rfl,.inr .deposit,rfl⟩
  obtain ⟨miss,i,eq⟩ := path_cover P j prior
  exact ⟨miss,.inl i,eq⟩

def pluralLeft (j : Paragraph) := pathLeft j && match j with
  | ⟨.notion,⟨0,_⟩⟩ | ⟨.performance,⟨17,_⟩⟩ | ⟨.performance,⟨18,_⟩⟩
  | ⟨.performance,⟨21,_⟩⟩ | ⟨.performance,⟨22,_⟩⟩ | ⟨.performance,⟨23,_⟩⟩ => false
  | _ => true

theorem pluralLeft_exact (j : Paragraph) :
    pluralLeft j = true ↔ (pluralBlock w).remaining j := by
  rw [pluralLeft,Bool.and_eq_true,pathLeft_exact P]
  constructor
  · rintro ⟨⟨need,off⟩,test⟩
    refine ⟨need,?_⟩
    rintro ⟨(i|i),e⟩
    · exact off ⟨i,e⟩
    change groupRoot i = j at e
    subst j
    cases i <;> contradiction
  rintro ⟨need,off⟩
  refine ⟨⟨need,?_⟩,?_⟩
  · rintro ⟨i,e⟩
    exact off ⟨.inl i,e⟩
  split
  · exact False.elim (off ⟨.inr .personal,rfl⟩)
  · exact False.elim (off ⟨.inr .shares,rfl⟩)
  · exact False.elim (off ⟨.inr .joint,rfl⟩)
  · exact False.elim (off ⟨.inr .recourse,rfl⟩)
  · exact False.elim (off ⟨.inr .competing,rfl⟩)
  · exact False.elim (off ⟨.inr .deposit,rfl⟩)
  rfl

def sixtyThreeRows := (pluralRows ++ pathAdded) ++ thirtyFourRows
theorem count_plural :
    sixtyThreeRows.length = 63 ∧
    (ParagraphReview.paragraphs.filter fun n => pluralLeft (leader n)).length = 42 ∧
    (roots.filter pluralLeft).length = 35 := ⟨rfl,rfl,rfl⟩

end Obligations.Audit.BookFill
