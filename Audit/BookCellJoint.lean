import Audit.BookCellPhase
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

def admissible (xs : Book) (g f : Allocation) (u v : Tables) :=
  complete zs held keys docs a d notes accounts old ls xs g f u v ∧
  ∀ p, live (old ++ xs) p →
    guarded p (past p) (ls p).keys (compact old) (u p) ∧
    guarded p (now p) (ls p).keys (compact xs) (v p)

def permitted (xs : Book) :=
  run ls past (BookPrior.start accounts) (fun p => (ls p).prior) old (old ++ xs) &&
  run ls now accounts (fun p => remaining (ls p)) xs (old ++ xs)

theorem refine105 (xs : Book) (rep : represents (read zs notes) xs)
    (g f : Allocation) (u v : Tables)
    (base : complete zs held keys docs a d notes accounts old ls xs g f u v) :
    permitted accounts old ls past now xs = true ↔
      ∃ g' f' u' v', admissible zs held keys docs a d notes accounts old ls past now xs g' f' u' v' := by
  have D := BookPrior.documents zs held keys docs a d notes accounts old xs rep
  have J := joint_iff zs held keys docs a d notes accounts xs rep
  obtain ⟨joint0,back⟩ := (D g f).mp base.1
  obtain ⟨ground,settle⟩ := (J f).mp joint0
  have hd (p) (h : live (old ++ xs) p) : distinct (ls p).keys := by
    obtain ⟨r,m,rfl⟩ := h
    exact (base.2 r m).1.1
  rw [permitted,Bool.and_eq_true,
    phase_exact _ _ _ _ _ _ back.1.1 (fun r m => (BookPrior.joined ..).mpr (.inl m)) hd,
    phase_exact _ _ _ _ _ _ settle.1 (fun r m => (BookPrior.joined ..).mpr (.inr m)) hd]
  constructor
  · rintro ⟨⟨g',u',sg,og⟩,f',v',sf,ofit⟩
    refine ⟨g',f',u',v',⟨(D _ _).mpr ⟨(J _).mpr ⟨ground,sf⟩,sg,back.2.1,?_⟩,?_⟩,
      fun p h => ⟨(og p h).2,(ofit p h).2⟩⟩
    · intro r m
      exact (back.2.2 r m).trans (congrArg Summary.credited (fixed_total _ _ r.body.pool _ _ back.1 sg))
    intro r m
    have l : live (old ++ xs) r.body.pool := ⟨r,m,rfl⟩
    exact ⟨(base.2 r m).1,(og _ l).1,(ofit _ l).1⟩
  rintro ⟨g',f',u',v',⟨h,s⟩,ok⟩
  obtain ⟨joint',back'⟩ := (D _ _).mp h
  refine ⟨⟨g',u',back'.1,?_⟩,f',v',((J _).mp joint').2,?_⟩
  · rintro p ⟨r,m,rfl⟩
    exact ⟨(s r m).2.1,(ok _ ⟨r,m,rfl⟩).1⟩
  rintro p ⟨r,m,rfl⟩
  exact ⟨(s r m).2.2,(ok _ ⟨r,m,rfl⟩).2⟩

variable [DecidableEq K]

def verify105 (ids : List I) :=
  BookApportion.check105 zs held keys docs a d notes accounts old ls ids &&
  permitted accounts old ls past now (entries zs notes ids)

theorem exact105 (ha : BookSemantic.model.admissible a) (ids : List I) (cover : ∀ i, i ∈ ids) :
    verify105 zs held keys docs a d notes accounts old ls past now ids = true ↔
      ∃ g f u v, admissible zs held keys docs a d notes accounts old ls past now
        (entries zs notes ids) g f u v := by
  rw [verify105,Bool.and_eq_true,BookApportion.exact105 _ _ _ _ _ _ _ _ _ _ ha ids cover]
  constructor
  · rintro ⟨⟨g,f,u,v,b⟩,pass⟩
    exact (refine105 _ _ _ _ _ _ _ _ _ _ _ _ _ (entries_exact zs notes ids cover) g f u v b).mp pass
  rintro ⟨g,f,u,v,h⟩
  exact ⟨⟨g,f,u,v,h.1⟩,(refine105 _ _ _ _ _ _ _ _ _ _ _ _ _ (entries_exact zs notes ids cover)
    g f u v h.1).mpr ⟨g,f,u,v,h⟩⟩

end Obligations.Audit.BookCell
