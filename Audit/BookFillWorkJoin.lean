import Audit.BookFillWorkRead
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open BookElection (Act)
variable {P : Type} [DecidableEq P]

variable {price : BookDeposit.Ledger P} (w : GroupFile price)
theorem work_left (i : WorkKey) : pluralLeft (workRoot i) = true := by cases i <;> rfl
def workApart : Split (pluralBlock w) (workBlock P) :=
  ⟨fun i j eq => ((pluralLeft_exact w _).mp (work_left j)).2 ⟨i,eq⟩⟩
def workBundle := combine (pluralBlock w) (workBlock P) (workApart w)

def workRows : List (Paragraph × Unit) :=
  [(⟨.notion,3⟩,()),
   (⟨.notion,4⟩,()),
   (⟨.notion,5⟩,()),
   (⟨.performance,1⟩,()),
   (⟨.performance,15⟩,()),
   (⟨.performance,16⟩,()),
   (⟨.liability,1⟩,()),
   (⟨.liability,4⟩,()),
   (⟨.liability,5⟩,()),
   (⟨.liability,7⟩,()),
   (⟨.liability,13⟩,()),
   (⟨.liability,14⟩,()),
   (⟨.termination,9⟩,()),
   (⟨.termination,10⟩,())]
def workAdded := workRows ++ (pluralRows ++ pathAdded)
theorem work_cover (j : Paragraph × Unit) (h : j ∈ workAdded) :
    missing j.1 ∧ ∃ i, leader j.1 = (workBundle w).root i := by
  rcases (ChoiceLossBook.mem_append ..).mp h with fresh|prior
  · simp [workRows] at fresh
    rcases fresh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨rfl,.inr .choice,rfl⟩
    · exact ⟨rfl,.inr .substitute,rfl⟩
    · exact ⟨rfl,.inr .court,rfl⟩
    · exact ⟨rfl,.inr .priority,rfl⟩
    · exact ⟨rfl,.inr .choice,rfl⟩
    · exact ⟨rfl,.inr .substitute,rfl⟩
    · exact ⟨rfl,.inr .cover,rfl⟩
    · exact ⟨rfl,.inr .retained,rfl⟩
    · exact ⟨rfl,.inr .expense,rfl⟩
    · exact ⟨rfl,.inr .extra,rfl⟩
    · exact ⟨rfl,.inr .delay,rfl⟩
    · exact ⟨rfl,.inr .delay,rfl⟩
    · exact ⟨rfl,.inr .route,rfl⟩
    · exact ⟨rfl,.inr .route,rfl⟩
  obtain ⟨miss,i,eq⟩ := plural_cover w j prior
  exact ⟨miss,.inl i,eq⟩

def workLeft (j : Paragraph) := pluralLeft j && match j with
  | ⟨.notion,⟨3,_⟩⟩
  | ⟨.notion,⟨4,_⟩⟩
  | ⟨.notion,⟨5,_⟩⟩
  | ⟨.performance,⟨1,_⟩⟩
  | ⟨.liability,⟨1,_⟩⟩
  | ⟨.liability,⟨4,_⟩⟩
  | ⟨.liability,⟨5,_⟩⟩
  | ⟨.liability,⟨7,_⟩⟩
  | ⟨.liability,⟨13,_⟩⟩
  | ⟨.termination,⟨9,_⟩⟩ => false
  | _ => true

theorem workLeft_exact (j : Paragraph) :
    workLeft j = true ↔ (workBundle w).remaining j := by
  rw [workLeft,Bool.and_eq_true,pluralLeft_exact w]
  constructor
  · rintro ⟨⟨need,off⟩,test⟩
    refine ⟨need,?_⟩
    rintro ⟨(i|i),e⟩
    · exact off ⟨i,e⟩
    change workRoot i = j at e
    subst j
    cases i <;> contradiction
  rintro ⟨need,off⟩
  refine ⟨⟨need,?_⟩,?_⟩
  · rintro ⟨i,e⟩
    exact off ⟨.inl i,e⟩
  split
  · exact False.elim (off ⟨.inr .choice,rfl⟩)
  · exact False.elim (off ⟨.inr .substitute,rfl⟩)
  · exact False.elim (off ⟨.inr .court,rfl⟩)
  · exact False.elim (off ⟨.inr .priority,rfl⟩)
  · exact False.elim (off ⟨.inr .cover,rfl⟩)
  · exact False.elim (off ⟨.inr .retained,rfl⟩)
  · exact False.elim (off ⟨.inr .expense,rfl⟩)
  · exact False.elim (off ⟨.inr .extra,rfl⟩)
  · exact False.elim (off ⟨.inr .delay,rfl⟩)
  · exact False.elim (off ⟨.inr .route,rfl⟩)
  rfl

def seventySevenRows := workAdded ++ thirtyFourRows
theorem count_work :
    seventySevenRows.length = 77 ∧
    (ParagraphReview.paragraphs.filter fun n => workLeft (leader n)).length = 28 ∧
    (roots.filter workLeft).length = 25 := ⟨rfl,rfl,rfl⟩
end Obligations.Audit.BookFill
