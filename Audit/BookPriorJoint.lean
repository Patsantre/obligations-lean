import Audit.BookPriorRecords
namespace Obligations.Audit.BookPrior
open EvidenceCopies BookIndemnity
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookFill BookFill.Intake BookSetoffIntake BookPositive
open BookSemantic (Input)
variable {I K B T : Type} [DecidableEq B] [DecidableEq T]
variable (zs : I → Desk.Form String B) (held : I → Bool) (keys : I → K)
  (docs : I → Evidence String T) (a : Input) (d : Int)
variable (notes : Option I → Voucher) (accounts : Accounts)
theorem joined (r : Line) (xs ys : Book) : r ∈ xs ++ ys ↔ r ∈ xs ∨ r ∈ ys := by
  induction xs <;> simp_all [or_assoc]

variable (old : Book)
def documented (g f : Allocation) :=
  joint zs held keys docs a d notes accounts f ∧ settled (start accounts) old g ∧
  (∀ x ∈ old, ∀ i, x.key ≠ (read zs notes i).key ∧ x.body.bank ≠ (read zs notes i).body.bank) ∧
  ∀ r, r ∈ old ∨ (∃ i, read zs notes i = r) →
    (accounts r.body.pool).prior = (report (start accounts) old r.body.pool g).credited

theorem documents (xs : Book) (rep : represents (read zs notes) xs) (g f : Allocation) :
    documented zs held keys docs a d notes accounts old g f ↔
      joint zs held keys docs a d notes accounts f ∧ backed accounts old xs g := by
  unfold represents at rep
  constructor
  · rintro ⟨ok,h,sep,s⟩
    refine ⟨ok,h,?_,?_⟩
    · intro x m y n
      obtain ⟨i,rfl⟩ := (rep y).mp n
      exact sep x m i
    simpa only [joined,rep] using s
  rintro ⟨ok,h,sep,s⟩
  refine ⟨ok,h,fun x m i => sep x m _ ((rep _).mpr ⟨i,rfl⟩),?_⟩
  simpa only [joined,rep] using s

theorem balance105 (xs : Book) (rep : represents (read zs notes) xs) (g f : Allocation)
    (h : documented zs held keys docs a d notes accounts old g f) (i : Option I) :
    let p := (read zs notes i).body.pool
    let u := report (start accounts) old p g
    let v := report accounts xs p f
    u.credited + v.credited + v.left = (accounts p).face ∧
    u.credited + v.credited = min (accounts p).face (u.eligible + v.eligible) := by
  obtain ⟨j,b⟩ := (documents _ _ _ _ _ _ _ _ _ xs rep g f).mp h
  exact combined _ _ _ _ _ b ((joint_iff _ _ _ _ _ _ _ _ _ rep _).mp j).2 _
    ⟨_,(joined ..).mpr (.inr ((rep _).mpr ⟨i,rfl⟩)),rfl⟩

variable [DecidableEq K]
def check105 (ids : List I) :=
  verify zs held keys docs a d notes accounts ids && verifyPrior accounts old (entries zs notes ids)

theorem exact105 (ha : BookSemantic.model.admissible a) (ids : List I) (cover : ∀ i, i ∈ ids) :
    check105 zs held keys docs a d notes accounts old ids = true ↔
      ∃ g f, documented zs held keys docs a d notes accounts old g f := by
  simp only [check105,Bool.and_eq_true,BookIndemnity.exact105 _ _ _ _ _ _ _ _ ha ids cover,
    prior_exact,documents _ _ _ _ _ _ _ _ _ _ (entries_exact zs notes ids cover)]
  exact ⟨fun ⟨⟨f,h⟩,g,k⟩ => ⟨g,f,h,k⟩,fun ⟨g,f,h,k⟩ => ⟨⟨f,h⟩,g,k⟩⟩

end Obligations.Audit.BookPrior
