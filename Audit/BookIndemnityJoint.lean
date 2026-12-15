import Audit.BookIndemnitySource
namespace Obligations.Audit.BookIndemnity
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookFill BookFill.Intake BookSetoffIntake BookPositive
open BookSemantic (Input)
variable {I K B T : Type} [DecidableEq B] [DecidableEq T]
variable (zs : I → Desk.Form String B) (held : I → Bool) (keys : I → K)
  (docs : I → Evidence String T) (a : Input) (d : Int)
variable (notes : Option I → Voucher) (accounts : Accounts)

def joint (f : Allocation) :=
  BookCaseKey.grounded zs held keys docs a d ∧
  ∃ (ps : I → Packet String B) (xs : Book),
    (∀ i, validForm (ps i) (zs i)) ∧ represents (restored notes ps) xs ∧ settled accounts xs f

theorem packets (h : BookCaseKey.grounded zs held keys docs a d) :
    ∃ ps : I → Packet String B, ∀ i, validForm (ps i) (zs i) := by
  obtain ⟨_,_,_,ps,_,_,_,_,_,_,_,_,_,_,all⟩ := h
  exact ⟨ps,fun i => (all i).1⟩

theorem joint_iff (xs : Book) (h : represents (read zs notes) xs) (f : Allocation) :
    joint zs held keys docs a d notes accounts f ↔
      BookCaseKey.grounded zs held keys docs a d ∧ settled accounts xs f := by
  constructor
  · rintro ⟨base,ps,ys,ok,reps,sol⟩
    rw [received _ _ _ ok] at reps
    exact ⟨base,(stable _ (consistent_book _ _ _ reps h) _).mp sol⟩
  rintro ⟨base,sol⟩
  obtain ⟨ps,ok⟩ := packets _ _ _ _ _ _ base
  exact ⟨base,ps,xs,ok,by rw [received _ _ _ ok]; exact h,sol⟩

theorem all_versions (f : Allocation) (h : joint zs held keys docs a d notes accounts f)
    (ps : I → Packet String B) (ok : ∀ i, validForm (ps i) (zs i))
    (xs : Book) (reps : represents (restored notes ps) xs) :
    settled accounts xs f ∧ ∀ i, let r := restored notes ps i
      respects r f ∧ f r.key ≤ r.body.paid := by
  have hit (i) := (reps _).mpr ⟨i,rfl⟩
  rw [received _ _ _ ok] at reps
  have sol := ((joint_iff _ _ _ _ _ _ _ _ xs reps f).mp h).2
  exact ⟨sol,fun i => ⟨sol.2.1 _ (hit i),
    Nat.le_trans (sol.2.1 _ (hit i)).1 (sol.1.2.1 _ (hit i)).2.2.2.1⟩⟩

variable [DecidableEq K]

def verify (ids : List I) :=
  BookCaseKey.check zs held keys docs a d ids && check accounts (entries zs notes ids)

theorem exact105 (ha : BookSemantic.model.admissible a) (ids : List I) (cover : ∀ i, i ∈ ids) :
    verify zs held keys docs a d notes accounts ids = true ↔
      ∃ f, joint zs held keys docs a d notes accounts f := by
  simp only [verify,Bool.and_eq_true,BookCaseKey.exact105 _ _ _ _ _ _ ha ids cover,
    BookIndemnity.check_exact,joint_iff _ _ _ _ _ _ _ _ _ (entries_exact zs notes ids cover)]
  exact ⟨fun ⟨h,f,p⟩ => ⟨f,h,p⟩,fun ⟨f,h,p⟩ => ⟨h,f,p⟩⟩

theorem witness105 (ha : BookSemantic.model.admissible a) (ids : List I) (cover : ∀ i, i ∈ ids)
    (ok : verify zs held keys docs a d notes accounts ids = true) :
    joint zs held keys docs a d notes accounts (allocate accounts (entries zs notes ids)) := by
  obtain ⟨old,pass⟩ := Bool.and_eq_true _ _ |>.mp ok
  exact (joint_iff _ _ _ _ _ _ _ _ _ (entries_exact zs notes ids cover) _).mpr
    ⟨(BookCaseKey.exact105 _ _ _ _ _ _ ha ids cover).mp old,computed _ _ pass⟩

def options (ids : List I) :=
  (BookUnified.solutions a.history.rows).filter (fun n => verify zs held keys docs a n notes accounts ids)

theorem list_exact (ha : BookSemantic.model.admissible a) (ids : List I) (cover : ∀ i, i ∈ ids) :
    d ∈ options zs held keys docs a notes accounts ids ↔
      ∃ f, joint zs held keys docs a d notes accounts f := by
  rw [options,List.mem_filter,exact105 _ _ _ _ _ _ _ _ ha ids cover]
  apply and_iff_right_of_imp
  rintro ⟨f,base,_⟩
  exact ((BookCaseKey.full_iff _ _ _ _ _ _ ha).mp ((BookCaseKey.document105 ..).mp base)).1

end Obligations.Audit.BookIndemnity
