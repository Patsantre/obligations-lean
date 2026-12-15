import Audit.BookVersionsRegister
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Events Sales.Timed Paragraphs BookSuretyPayment
variable (s : Source P r)
variable (src : I → Source P r)

theorem register_exact :
    JointlyRealizable (family (books src) (ties src)) ↔ ∃ reg, ∀ i, reflects (src i) reg := by
  constructor
  · intro joint
    obtain ⟨court,part⟩ := (sources105 src).mp joint
    letI : ∀ k, Decidable (∃ i, courtRef (src i) = k) := fun _ => Classical.propDecidable _
    let reg : Register P := {
      court := fun k => if h : ∃ i, courtRef (src i) = k then (src h.choose).penalty else none
      bank := fun k => (amount_for src part k).choose }
    refine ⟨reg,?_⟩
    intro i
    constructor
    · have h : ∃ j, courtRef (src j) = courtRef (src i) := ⟨i,rfl⟩
      simp only [reg,dif_pos h]
      have eq := h.choose_spec.symm
      exact court i _ ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩
    have act : serves src i (reg.bank (bankRef (src i))) :=
      (amount_for src part (bankRef (src i))).choose_spec i rfl
    intro n e
    have eq : share (src i) reg = reg.bank (bankRef (src i)) := by
      unfold serves inputs at act
      unfold share
      rw [Nat.max_eq_right act.1.1,Nat.min_eq_right act.1.2]
    rw [eq]
    exact act.2 n e
  rintro ⟨reg,h⟩
  apply (family_exact ..).mpr
  apply (choices (inputs src) _ _ (fun i => (src i).describes)).mpr
  exact ⟨_,shared reg src h⟩

theorem no_observations (absent : ∀ i, (src i).difference = none) :
    JointlyRealizable (family (books src) (ties src)) ↔ penalties src := by
  rw [sources105]
  apply and_iff_left
  intro i j n m _ hi _
  rw [absent i] at hi
  contradiction

end Obligations.Audit.BookFill.Versions
