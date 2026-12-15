import Audit.BookVersionsFacts
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Sales.Timed Paragraphs ParagraphSources BookSuretyPayment

variable (src : I → Source P r)

theorem facts_exact105 :
    uniform105 (books src) ↔ awardsAgree src ∧ sharesAgree src := by
  rw [uniform_exact,choices (inputs src) (books src) everywhere (fun i => (src i).describes)]
  constructor
  · rintro ⟨x,ok,agree⟩
    refine ⟨fun i j e => (agree i j).1 ⟨trivial,e⟩,?_⟩
    intro i j n m eq hn hm
    have left := ((amount_exact _ _).mp (ok i)).2.2 n hn
    have right := ((amount_exact _ _).mp (ok j)).2.2 m hm
    exact left.symm.trans ((congrArg Int.ofNat ((agree i j).2.1 ⟨trivial,eq⟩)).trans right)
  rintro ⟨court,part⟩
  let v := fun key => Classical.choose (amount_by_input src part key)
  let x := fun i => Choice.mk (v (bankFacts src i)) (fee (src i),fee (src i))
  refine ⟨x,?_,?_⟩
  · intro i
    have s := (amount_by_input src part (bankFacts src i)).choose_spec i rfl
    exact (amount_exact _ _).mpr ⟨s.1,rfl,s.2⟩
  intro i j
  exact ⟨fun h => court i j h.2,fun h => congrArg v h.2,
    fun h => congrArg (fun n => (n,n)) (fee_by_input src i j h.2)⟩

def oneLaw := uniform105 (Sales.Timed.revised (books (original src)) (correction src))

theorem law_exact :
    oneLaw src ↔ awardsAgree src ∧ sharesAgree src := by
  rw [oneLaw,uniform_exact,baseline_equiv,← uniform_exact,facts_exact105]
  constructor
  · rintro ⟨court,part⟩
    exact ⟨fun i j => court (unchanged src i) (unchanged src j),
      fun i j => part (unchanged src i) (unchanged src j)⟩
  rintro ⟨court,part⟩
  exact ⟨fun i j => court i.1 j.1,fun i j => part i.1 j.1⟩

theorem law_implies_combined (h : oneLaw src) : JointlyRealizable (combined src) := by
  obtain ⟨court,bank⟩ := (law_exact src).mp h
  exact (simultaneous_revisions src).mpr
    ⟨fun i j h => court i j h.2,fun i j n m h => bank i j n m (congrArg Prod.snd h)⟩

end Obligations.Audit.BookFill.Versions
