import Audit.BookIndemnityRange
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

def amounts [DecidableEq K] (ids : List I) (i : Option I) :=
  if BookCaseKey.check zs held keys docs a d ids then
    values accounts (entries zs notes ids) (read zs notes i)
  else []

theorem amounts105 [DecidableEq K] (ha : BookSemantic.model.admissible a)
    (ids : List I) (cover : ∀ i, i ∈ ids) (i : Option I) (n : Nat) :
    n ∈ amounts zs held keys docs a d notes accounts ids i ↔
      ∃ f, joint zs held keys docs a d notes accounts f ∧ f (notes i).receipt = n := by
  have reps := entries_exact zs notes ids cover
  have hit := (reps (read zs notes i)).mpr ⟨i,rfl⟩
  have eq : (read zs notes i).key = (notes i).receipt := by cases i <;> rfl
  unfold amounts
  split
  · rename_i h
    have base := (BookCaseKey.exact105 _ _ _ _ _ _ ha ids cover).mp h
    rw [values_exact _ _ n _ hit,eq]
    simp only [joint_iff _ _ _ _ _ _ _ _ _ reps,base,true_and]
  rename_i failed
  have no := mt (BookCaseKey.exact105 _ _ _ _ _ _ ha ids cover).mpr failed
  exact ⟨fun h => (by cases h),fun ⟨_,sol,_⟩ => (no sol.1).elim⟩

theorem no_double105 (f : Allocation) (h : joint zs held keys docs a d notes accounts f)
    (xs : Book) (rep : represents (read zs notes) xs) (i : Option I) :
    let p := (notes i).pool
    let out := report accounts xs p f
    balance accounts p out ∧ (accounts p).prior + out.credited + out.left = (accounts p).face ∧
      out.credited = min (room (accounts p)) out.eligible := by
  have ok := ((joint_iff _ _ _ _ _ _ _ _ _ rep f).mp h).2
  have hit := (rep (read zs notes i)).mpr ⟨i,rfl⟩
  have e : (read zs notes i).body.pool = (notes i).pool := by cases i <;> rfl
  exact ⟨conserved _ _ _ _ ok,no_double _ _ _ _ ok ⟨_,hit,e⟩,
    ((correspondence ..).mp ok).2.2 _⟩

theorem for_one (l : BookBank.Ledger String) (k : BookFill.Events.BankId String) (p : String)
    (a : Accounts) (room_eq : room (a p) = l.balance) :
    let x := payment k l.contract.paid ⟨"one",p,l.contract.paid,none⟩
    required a [x] p = BookCash.overlap l := by
  dsimp only
  rw [required,room_eq]
  change min l.balance ((if p = p then l.contract.paid else 0) + 0) = _
  rw [if_pos rfl,Nat.add_zero]
  rfl

end Obligations.Audit.BookIndemnity
