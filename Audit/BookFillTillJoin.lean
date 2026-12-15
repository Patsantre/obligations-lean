import Audit.BookFillTillLaw
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open BookElection (Act)
variable {P : Type} [DecidableEq P]

variable {price : BookDeposit.Ledger P} (w : GroupFile price) {B : Type} [DecidableEq B] (cash : Till P B)
theorem till_left (i : TillKey) : exchangeLeft (tillRoot i) = true := by cases i <;> rfl
def tillApart : Split (exchangeBundle w) (tillBlock cash) :=
  ⟨fun i j eq => ((exchangeLeft_exact w _).mp (till_left j)).2 ⟨i,eq⟩⟩
def tillBundle := combine (exchangeBundle w) (tillBlock cash) (tillApart w cash)

def tillRows : List (Paragraph × Unit) :=
  [(⟨.performance,0⟩,()),
   (⟨.performance,2⟩,()),
   (⟨.performance,5⟩,()),
   (⟨.performance,6⟩,()),
   (⟨.performance,8⟩,()),
   (⟨.performance,9⟩,()),
   (⟨.performance,10⟩,()),
   (⟨.performance,11⟩,()),
   (⟨.performance,13⟩,()),
   (⟨.liability,0⟩,()),
   (⟨.liability,8⟩,()),
   (⟨.liability,12⟩,())]
def tillAdded := tillRows ++ exchangeAdded
theorem till_cover (j : Paragraph × Unit) (h : j ∈ tillAdded) :
    missing j.1 ∧ ∃ i, leader j.1 = (tillBundle w cash).root i := by
  rcases (ChoiceLossBook.mem_append ..).mp h with fresh|prior
  · simp [tillRows] at fresh
    rcases fresh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨rfl,.inr .proper,rfl⟩
    · exact ⟨rfl,.inr .fee,rfl⟩
    · exact ⟨rfl,.inr .recipient,rfl⟩
    · exact ⟨rfl,.inr .payer,rfl⟩
    · exact ⟨rfl,.inr .early,rfl⟩
    · exact ⟨rfl,.inr .wire,rfl⟩
    · exact ⟨rfl,.inr .currency,rfl⟩
    · exact ⟨rfl,.inr .use,rfl⟩
    · exact ⟨rfl,.inr .fee,rfl⟩
    · exact ⟨rfl,.inr .loss,rfl⟩
    · exact ⟨rfl,.inr .cap,rfl⟩
    · exact ⟨rfl,.inr .conduct,rfl⟩
  obtain ⟨miss,i,eq⟩ := exchange_cover w j prior
  exact ⟨miss,.inl i,eq⟩

def tillLeft (j : Paragraph) := exchangeLeft j && match j with
  | ⟨.performance,⟨0,_⟩⟩
  | ⟨.performance,⟨2,_⟩⟩
  | ⟨.performance,⟨5,_⟩⟩
  | ⟨.performance,⟨6,_⟩⟩
  | ⟨.performance,⟨8,_⟩⟩
  | ⟨.performance,⟨9,_⟩⟩
  | ⟨.performance,⟨10,_⟩⟩
  | ⟨.performance,⟨11,_⟩⟩
  | ⟨.liability,⟨0,_⟩⟩
  | ⟨.liability,⟨8,_⟩⟩
  | ⟨.liability,⟨12,_⟩⟩ => false
  | _ => true

theorem tillLeft_exact (j : Paragraph) :
    tillLeft j = true ↔ (tillBundle w cash).remaining j := by
  rw [tillLeft,Bool.and_eq_true,exchangeLeft_exact w]
  constructor
  · rintro ⟨⟨need,off⟩,test⟩
    refine ⟨need,?_⟩
    rintro ⟨(i|i),e⟩
    · exact off ⟨i,e⟩
    change tillRoot i = j at e
    subst j
    cases i <;> contradiction
  rintro ⟨need,off⟩
  refine ⟨⟨need,?_⟩,?_⟩
  · rintro ⟨i,e⟩
    exact off ⟨.inl i,e⟩
  split
  · exact False.elim (off ⟨.inr .proper,rfl⟩)
  · exact False.elim (off ⟨.inr .fee,rfl⟩)
  · exact False.elim (off ⟨.inr .recipient,rfl⟩)
  · exact False.elim (off ⟨.inr .payer,rfl⟩)
  · exact False.elim (off ⟨.inr .early,rfl⟩)
  · exact False.elim (off ⟨.inr .wire,rfl⟩)
  · exact False.elim (off ⟨.inr .currency,rfl⟩)
  · exact False.elim (off ⟨.inr .use,rfl⟩)
  · exact False.elim (off ⟨.inr .loss,rfl⟩)
  · exact False.elim (off ⟨.inr .cap,rfl⟩)
  · exact False.elim (off ⟨.inr .conduct,rfl⟩)
  rfl

def ninetyTwoRows := tillAdded ++ thirtyFourRows
theorem count_till :
    ninetyTwoRows.length = 92 ∧
    (ParagraphReview.paragraphs.filter fun n => tillLeft (leader n)).length = 13 ∧
    (roots.filter tillLeft).length = 11 := ⟨rfl,rfl,rfl⟩
end Obligations.Audit.BookFill
