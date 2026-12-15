import Audit.BookCellInspect
namespace Obligations.Audit.BookCell
open EvidenceCopies BookIndemnity BookApportion
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookFill BookFill.Intake BookSetoffIntake BookPositive
open BookSemantic (Input)
variable {I K B T : Type} [DecidableEq B] [DecidableEq T]
variable (zs : I → Desk.Form String B) (held : I → Bool) (keys : I → K)
  (docs : I → Evidence String T) (a : Input) (d : Int)
variable (notes : Option I → Voucher) (accounts : Accounts)
variable (old : Book) (ls : BookApportion.Schedule) (past now : Rules)

variable (xs : Book) (r : Line) (j : String) (n : Nat)

theorem pinned (mem : r ∈ compact xs) (col : j ∈ (ls r.body.pool).keys)
    (g f : Allocation) (u v : Tables) :
    admissible zs held keys docs a d notes accounts old ls past
      (pin now r.body.pool r.key j n) xs g f u v ↔
    admissible zs held keys docs a d notes accounts old ls past now xs g f u v ∧
      v r.body.pool r.key j = n := by
  have l : live (old ++ xs) r.body.pool :=
    ⟨r,(BookPrior.joined ..).mpr (.inr (source _ _ mem)),rfl⟩
  have e := pin_iff now ls xs (old ++ xs) v r mem l j col n
  constructor
  · rintro ⟨base,b⟩
    obtain ⟨h,eq⟩ := e.mp (fun p hp => (b p hp).2)
    exact ⟨⟨base,fun p hp => ⟨(b p hp).1,h p hp⟩⟩,eq⟩
  rintro ⟨⟨base,b⟩,eq⟩
  have h := e.mpr ⟨fun p hp => (b p hp).2,eq⟩
  exact ⟨base,fun p hp => ⟨(b p hp).1,h p hp⟩⟩

variable [DecidableEq K]

def options105 (ids : List I) :=
  (upto r.body.eligible).filter fun m =>
    verify105 zs held keys docs a d notes accounts old ls past (pin now r.body.pool r.key j m) ids

theorem options_exact (ha : BookSemantic.model.admissible a) (ids : List I)
    (cover : ∀ i, i ∈ ids) (mem : r ∈ compact (entries zs notes ids))
    (col : j ∈ (ls r.body.pool).keys) :
    n ∈ options105 zs held keys docs a d notes accounts old ls past now r j ids ↔
    ∃ g f u v, admissible zs held keys docs a d notes accounts old ls past now
      (entries zs notes ids) g f u v ∧ v r.body.pool r.key j = n := by
  simp only [options105,List.mem_filter,upto_exact,
    BookCell.exact105 _ _ _ _ _ _ _ _ _ _ _ _ ha ids cover,
    pinned _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mem col]
  apply and_iff_right_of_imp
  rintro ⟨g,f,u,v,h,rfl⟩
  have orig := source _ _ mem
  have s := ((joint_iff _ _ _ _ _ _ _ _ _ (entries_exact zs notes ids cover) f).mp h.1.1.1).2
  have b := (h.1.2 r ((BookPrior.joined ..).mpr (.inr orig))).2.2.1 r mem
  rw [draw,if_pos rfl] at b
  exact Nat.le_trans (part _ _ _ col) (b.symm ▸ (s.2.1 _ orig).1)

end Obligations.Audit.BookCell
