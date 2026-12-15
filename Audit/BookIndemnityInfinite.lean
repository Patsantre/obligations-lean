import Audit.BookIndemnityExact
namespace Obligations.Audit.BookIndemnity
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookSync (history key file freeze)
open BookCaseKey (second)
open BookUnified (solutions firstRecord)

open BookPositive (form actual)
open BookSetoffIntake (Idx version attached)
open BookFill.Intake.Examples (locked)

def repeated (_ : Option Idx) : Voucher := ⟨"A","цена",450,none⟩

theorem one_receipt (i : Option Idx) : read (form actual) repeated i = left none := by
  rcases i with _|⟨n,b⟩
  · rfl
  cases b <;> rfl

theorem represents_one : represents (read (form actual) repeated) [left none] := by
  intro r
  simp only [List.mem_cons,List.not_mem_nil,or_false,one_receipt]
  constructor
  · exact fun h => ⟨none,h.symm⟩
  rintro ⟨_,h⟩
  exact h.symm

theorem infinite105 (d : Int) :
    (∃ f, joint (form actual) (locked false) version attached history d repeated (ledger 0) f) ↔ d=17 := by
  have pass : check (ledger 0) [left none] = true := by decide
  obtain ⟨f,h⟩ := (check_exact ..).mp pass
  have base : BookCaseKey.grounded (form actual) (locked false) version attached history d ↔ d=17 := by
    rw [BookCaseKey.document105,BookCaseKey.inherited history (BookSemantic.nonempty .author)]
    exact and_iff_right_of_imp (by rintro rfl;change (17:Int) ∈ solutions [firstRecord];decide)
  constructor
  · rintro ⟨_,p⟩
    exact base.mp p.1
  intro e
  exact ⟨f,(joint_iff _ _ _ _ _ _ _ _ _ represents_one f).mpr ⟨base.mpr e,h⟩⟩

theorem infinite_report (xs : Book) (h : represents (read (form actual) repeated) xs)
    (f : Allocation) (hf : settled (ledger 0) xs f) :
    report (ledger 0) xs "цена" f = ⟨450,450,290,160,0⟩ := by
  have pass : check (ledger 0) [left none] = true := by decide
  rw [copy_total _ _ _ _ (consistent_book _ _ _ h represents_one) _ _ hf (computed _ _ pass)]
  decide

end Obligations.Audit.BookIndemnity
