import Audit.BookFillExchangeRead
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open BookElection (Act)
variable {P : Type} [DecidableEq P]

variable {price : BookDeposit.Ledger P} (w : GroupFile price)
theorem exchange_left (i : ExchangeKey) : workLeft (exchangeRoot i) = true := by cases i <;> rfl
def exchangeApart : Split (workBundle w) (exchangeBlock P) :=
  ⟨fun i j eq => ((workLeft_exact w _).mp (exchange_left j)).2 ⟨i,eq⟩⟩
def exchangeBundle := combine (workBundle w) (exchangeBlock P) (exchangeApart w)

def exchangeRows : List (Paragraph × Unit) :=
  [(⟨.performance,3⟩,()),
   (⟨.performance,24⟩,()),
   (⟨.performance,25⟩,())]
def exchangeAdded := exchangeRows ++ workAdded
theorem exchange_cover (j : Paragraph × Unit) (h : j ∈ exchangeAdded) :
    missing j.1 ∧ ∃ i, leader j.1 = (exchangeBundle w).root i := by
  rcases (ChoiceLossBook.mem_append ..).mp h with fresh|prior
  · simp [exchangeRows] at fresh
    rcases fresh with rfl|rfl|rfl
    · exact ⟨rfl,.inr .notice,rfl⟩
    · exact ⟨rfl,.inr .condition,rfl⟩
    · exact ⟨rfl,.inr .reciprocal,rfl⟩
  obtain ⟨miss,i,eq⟩ := work_cover w j prior
  exact ⟨miss,.inl i,eq⟩

def exchangeLeft (j : Paragraph) := workLeft j && match j with
  | ⟨.performance,⟨3,_⟩⟩
  | ⟨.performance,⟨24,_⟩⟩
  | ⟨.performance,⟨25,_⟩⟩ => false
  | _ => true

theorem exchangeLeft_exact (j : Paragraph) :
    exchangeLeft j = true ↔ (exchangeBundle w).remaining j := by
  rw [exchangeLeft,Bool.and_eq_true,workLeft_exact w]
  constructor
  · rintro ⟨⟨need,off⟩,test⟩
    refine ⟨need,?_⟩
    rintro ⟨(i|i),e⟩
    · exact off ⟨i,e⟩
    change exchangeRoot i = j at e
    subst j
    cases i <;> contradiction
  rintro ⟨need,off⟩
  refine ⟨⟨need,?_⟩,?_⟩
  · rintro ⟨i,e⟩
    exact off ⟨.inl i,e⟩
  split
  · exact False.elim (off ⟨.inr .notice,rfl⟩)
  · exact False.elim (off ⟨.inr .condition,rfl⟩)
  · exact False.elim (off ⟨.inr .reciprocal,rfl⟩)
  rfl

def eightyRows := exchangeAdded ++ thirtyFourRows
theorem count_exchange :
    eightyRows.length = 80 ∧
    (ParagraphReview.paragraphs.filter fun n => exchangeLeft (leader n)).length = 25 ∧
    (roots.filter exchangeLeft).length = 22 := ⟨rfl,rfl,rfl⟩
end Obligations.Audit.BookFill
