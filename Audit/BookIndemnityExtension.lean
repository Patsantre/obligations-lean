import Audit.BookIndemnityInfinite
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

theorem zero_sum (xs : Book) (p : String) : total p (fun _ => 0) xs = 0 := by
  induction xs <;> simp_all [total]

theorem blank_check (xs : Book) (blank : ∀ r ∈ xs, r.value = none) :
    check accounts xs = true ↔ clean accounts xs := by
  rw [checked]
  refine ⟨And.left,fun ok => ⟨ok,?_⟩⟩
  intro p
  have lo := same_total (compact xs) p low (fun _ => 0)
    (fun x m => by simp [low,blank x (EvidenceCopies.source _ _ m)])
  have hi := same_total (compact xs) p high gross
    (fun x m => by simp [high,gross,blank x (EvidenceCopies.source _ _ m)])
  rw [lo,zero_sum,hi,required]
  omega

theorem extension105 (xs : Book) (reps : represents (read zs notes) xs)
    (blank : ∀ r ∈ xs, r.value = none) :
    (∃ f, joint zs held keys docs a d notes accounts f) ↔
      BookCaseKey.grounded zs held keys docs a d ∧ clean accounts xs := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨base,k⟩ := (joint_iff _ _ _ _ _ _ _ _ _ reps f).mp h
    exact ⟨base,k.1⟩
  rintro ⟨base,ok⟩
  exact ⟨_,(joint_iff _ _ _ _ _ _ _ _ _ reps _).mpr
    ⟨base,computed _ _ ((blank_check accounts xs blank).mpr ok)⟩⟩

end Obligations.Audit.BookIndemnity
