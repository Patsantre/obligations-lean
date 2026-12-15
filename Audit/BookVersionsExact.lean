import Audit.BookVersionsParts
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin
open BookBankGap (result lo hi)
variable (src : I → Source P r)
local notation "Docs" => inputs src
local notation "Books" => books src
local notation "Ties" => ties src
local notation "Linked" => linkedTopic (books src) (ties src)
open Sales.Timed

theorem documents_exact :
    (∃ x, consistent Docs (Linked) x) ↔ penalties src ∧ sameParts src := by
  constructor
  · rintro ⟨x,ok,agree⟩
    refine ⟨fun i j => (agree i j).1,?_⟩
    intro i j n m id hn hm
    have left := ((amount_exact _ _).mp (ok i)).2.2 n hn
    have right := ((amount_exact _ _).mp (ok j)).2.2 m hm
    exact left.symm.trans ((congrArg Int.ofNat ((agree i j).2.1
      ((same_question ..).mp id))).trans right)
  rintro ⟨court,part⟩
  let v := fun key => Classical.choose (amount_for src part key)
  let x := fun i => Choice.mk (v (question src i)) (fee (src i),fee (src i))
  refine ⟨x,?_,?_⟩
  · intro i
    have s := Classical.choose_spec (amount_for src part (question src i)) i rfl
    exact (amount_exact _ _).mpr ⟨s.1,rfl,s.2⟩
  intro i j
  exact ⟨court i j,fun h => congrArg v ((same_question ..).mpr h),
    fun h => congrArg (fun n => (n,n)) (fee_equal src i j h)⟩

theorem sources105 :
    JointlyRealizable (family Books Ties) ↔ penalties src ∧ sameParts src := by
  rw [family_exact,choices Docs Books Ties (fun i => (src i).describes),documents_exact]

theorem revisions105 (change : ∀ i, Revision (books src i)) :
    JointlyRealizable (family (Sales.Timed.revised Books change) Ties) ↔ penalties src ∧ sameParts src := by
  rw [family_exact,baseline_equiv,← family_exact,sources105]

theorem linked105 (edge : Portfolio.Links I) (scope : (I → Lawsuits String P) → Prop)
    (used : ∃ h, scope h) :
    JointlyRealizable (simultaneous105 Books edge scope Ties) ↔
      (penalties src ∧ sameParts src) ∧ worldRanges Books edge scope := by
  rw [simultaneous_exact _ _ _ _ used,← finite_iff,← picks_iff,← family_exact,sources105]

end Obligations.Audit.BookFill.Versions
