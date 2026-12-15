import Audit.BookExpenseLinkHistory
namespace Obligations.Audit.BookExpenseLink
open IndependentGuarantee IndependentGuarantee.BeneficiaryLiability IndependentGuarantee.Variation
open BookCashBankTests (L over award2 check2)
open BookBankGap (actual)
open BookBeneficiary (Point assigned)
open BookUnified (burden contribution ledger105)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
open BookAuthorArchive BookCoercion BookFill.ChargeTests

open BookBeneficiary
variable {I : Type} (reports : I → List Point)

def present (a : Point) := ∃ i, a ∈ reports i

noncomputable def rows : List Point :=
  letI dec : ∀ a, Decidable (present reports a) := fun _ => Classical.propDecidable _
  ((BookBridge.through 420).bind fun n =>
    (BookBridge.through 50).map (fun k => Point.mk n k)).filter (fun a => decide (present reports a))

theorem mem_rows (a : Point) :
    a ∈ rows reports ↔ a.reimbursed ≤ 420 ∧ a.attributable ≤ 50 ∧ present reports a := by
  cases a
  have bind (xs : List Nat) (f : Nat → List Point) (p : Point) :
      p ∈ xs.bind f ↔ ∃ n ∈ xs, p ∈ f n := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      change p ∈ f x ++ xs.bind f ↔ _
      simp [ChoiceLossBook.mem_append,ih]
  simp [rows,List.mem_filter,List.mem_map,bind,BookBridge.mem,and_assoc]

def bounded := ∀ i, ∀ a ∈ reports i, a.reimbursed ≤ 420 ∧ a.attributable ≤ 50
def shared (d : Int) :=
  ∃ f, f contribution = burden d ∧ consistent 450 50 [] f ∧
    ∀ i, consistent 450 50 (reports i) f

theorem share_rows (bound : bounded reports) (d : Int) :
    shared reports d ↔ ∃ f, consistent 450 50 (rows reports) f ∧ f contribution = burden d := by
  constructor
  · rintro ⟨f,h,⟨a,e,alloc⟩,each⟩
    refine ⟨f,⟨a,?_,alloc⟩,h⟩
    intro p m
    simp only [anchors,List.mem_cons] at m
    rcases m with rfl|rfl|m
    · exact e _ (.head _)
    · exact e _ (.tail _ (.head _))
    obtain ⟨i,hp⟩ := ((mem_rows reports p).mp m).2.2
    exact (each i).2.1 p (.tail _ (.tail _ hp))
  rintro ⟨f,⟨a,e,alloc⟩,h⟩
  have sub (xs : List Point) (inc : ∀ y ∈ xs, y ∈ rows reports) : consistent 450 50 xs f := by
    refine ⟨a,?_,alloc⟩
    intro p m
    apply e
    simp only [anchors,List.mem_cons] at m ⊢
    exact m.imp_right (fun u => u.imp_right (inc p))
  refine ⟨f,h,sub [] (by simp),fun i => sub _ ?_⟩
  intro y m
  exact (mem_rows ..).mpr ⟨(bound i y m).1,(bound i y m).2,i,m⟩

end Obligations.Audit.BookExpenseLink
