import Audit.BookApportionPeriods
namespace Obligations.Audit.BookApportion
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

abbrev Schedule := String → Losses
abbrev Tables := String → Matrix

variable (old : Book) (ls : Schedule)

def complete (xs : Book) (g f : Allocation) (u v : Tables) :=
  BookPrior.documented zs held keys docs a d notes accounts old g f ∧
  ∀ r ∈ old ++ xs, let p := r.body.pool
    matchesAccount (accounts p) (ls p) ∧ splitBoth p (ls p) old xs g f (u p) (v p)

theorem extension105 (xs : Book) (rep : represents (read zs notes) xs) (g f : Allocation) :
    (∃ u v, complete zs held keys docs a d notes accounts old ls xs g f u v) ↔
    BookPrior.documented zs held keys docs a d notes accounts old g f ∧
    ∀ r ∈ old ++ xs, matchesAccount (accounts r.body.pool) (ls r.body.pool) := by
  constructor
  · rintro ⟨u,v,h,s⟩
    exact ⟨h,fun r m => (s r m).1⟩
  rintro ⟨h,s⟩
  obtain ⟨j,b⟩ := (BookPrior.documents _ _ _ _ _ _ _ _ _ xs rep g f).mp h
  have k := ((joint_iff _ _ _ _ _ _ _ _ _ rep f).mp j).2
  exact ⟨fun p => distribute p g (ls p).prior (ls p).keys (compact old),
    fun p => distribute p f (remaining (ls p)) (ls p).keys (compact xs),
    h,fun r m => ⟨s r m,refineBoth _ _ _ _ _ _ _ b k ⟨r,m,rfl⟩ (s r m)⟩⟩

theorem bounds105 (xs : Book) (rep : represents (read zs notes) xs) (g f : Allocation)
    (u v : Tables) (ok : complete zs held keys docs a d notes accounts old ls xs g f u v)
    (r : Line) (m : r ∈ old ++ xs) (k : String) (mem : k ∈ (ls r.body.pool).keys) :
    let p := r.body.pool
    used p (compact old) (u p) k = (ls p).prior k ∧
    used p (compact old) (u p) k + used p (compact xs) (v p) k ≤ (ls p).face k := by
  have b := ((BookPrior.documents _ _ _ _ _ _ _ _ _ xs rep g f).mp ok.1).2
  exact each_loss _ _ _ _ _ _ _ b ⟨r,m,rfl⟩ (ok.2 r m).1 _ _ (ok.2 r m).2 k mem

variable [DecidableEq K]

def check105 (ids : List I) :=
  BookPrior.check105 zs held keys docs a d notes accounts old ids &&
  (old ++ entries zs notes ids).all (fun r => inspect (accounts r.body.pool) (ls r.body.pool))

theorem exact105 (ha : BookSemantic.model.admissible a) (ids : List I) (cover : ∀ i, i ∈ ids) :
    check105 zs held keys docs a d notes accounts old ls ids = true ↔
      ∃ g f u v, complete zs held keys docs a d notes accounts old ls (entries zs notes ids) g f u v := by
  simp only [check105,Bool.and_eq_true,BookPrior.exact105 _ _ _ _ _ _ _ _ _ ha ids cover,
    List.all_eq_true,inspect_exact,extension105 _ _ _ _ _ _ _ _ _ _ _ (entries_exact zs notes ids cover)]
  exact ⟨fun ⟨⟨g,f,h⟩,s⟩ => ⟨g,f,h,s⟩,fun ⟨g,f,h,s⟩ => ⟨⟨g,f,h⟩,s⟩⟩

end Obligations.Audit.BookApportion
