import Audit.BookCitationRules
namespace Obligations.Audit.BookCitation
open EvidenceCopies BookIndemnity BookApportion BookCell
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookFill BookFill.Intake BookSetoffIntake BookPositive
open BookSemantic (Input)
variable {I K B T : Type} [DecidableEq B] [DecidableEq T]
variable (zs : I → Desk.Form String B) (held : I → Bool) (keys : I → K)
  (docs : I → Evidence String T) (a : Input) (d : Int)
variable (notes : Option I → Voucher) (accounts : Accounts)
variable (old : Book) (ls : BookApportion.Schedule) (past now : List Direction)

def supported (xs : Book) (g f : Allocation) (u v : Tables) :=
  complete zs held keys docs a d notes accounts old ls xs g f u v ∧
  evidence ls old past u ∧ evidence ls xs now v

def allLinked (ls : BookApportion.Schedule) (old xs : Book) (ps ns : List Direction) :=
  linked ls old xs ps && linked ls xs old ns

theorem equivalent (xs : Book) (rep : represents (read zs notes) xs) (g f : Allocation) (u v : Tables) :
    supported zs held keys docs a d notes accounts old ls past now xs g f u v ↔
    allLinked ls old xs past now = true ∧
    BookCell.admissible zs held keys docs a d notes accounts old ls
      (compile past) (compile now) xs g f u v := by
  rw [supported,evidence_exact,evidence_exact,allLinked,Bool.and_eq_true,linked_exact,linked_exact]
  have eq (h : complete zs held keys docs a d notes accounts old ls xs g f u v)
      (l : ∀ x ∈ past, located ls old x) (r : ∀ x ∈ now, located ls xs x) :
      BookCell.admissible zs held keys docs a d notes accounts old ls
        (compile past) (compile now) xs g f u v ↔ obey past u ∧ obey now v := by
    obtain ⟨joint0,b⟩ := (BookPrior.documents _ _ _ _ _ _ _ _ _ _ rep g f).mp h.1
    have ok := ((joint_iff _ _ _ _ _ _ _ _ _ rep f).mp joint0).2
    rw [← compile_exact _ _ (old ++ xs) _ _ b.1.1.1 (fun y m => (BookPrior.joined ..).mpr (.inl m)) l,
      ← compile_exact _ _ (old ++ xs) _ _ ok.1.1 (fun y m => (BookPrior.joined ..).mpr (.inr m)) r]
    exact ⟨fun z => ⟨fun p m => (z.2 p m).1,fun p m => (z.2 p m).2⟩,
      fun ⟨x,y⟩ => ⟨h,fun p m => ⟨x p m,y p m⟩⟩⟩
  constructor
  · rintro ⟨h,⟨l,x⟩,r,y⟩
    exact ⟨⟨l,r⟩,(eq h l r).mpr ⟨x,y⟩⟩
  rintro ⟨⟨l,r⟩,h⟩
  obtain ⟨x,y⟩ := (eq h.1 l r).mp h
  exact ⟨h.1,⟨l,x⟩,r,y⟩

variable [DecidableEq K]
def check105 (ids : List I) :=
  allLinked ls old (entries zs notes ids) past now &&
  BookCell.verify105 zs held keys docs a d notes accounts old ls (compile past) (compile now) ids

theorem exact105 (ha : BookSemantic.model.admissible a) (ids : List I) (cover : ∀ i, i ∈ ids) :
    check105 zs held keys docs a d notes accounts old ls past now ids = true ↔
    ∃ g f u v, supported zs held keys docs a d notes accounts old ls past now
      (entries zs notes ids) g f u v := by
  simp only [check105,Bool.and_eq_true,BookCell.exact105 _ _ _ _ _ _ _ _ _ _ _ _ ha ids cover,
    equivalent _ _ _ _ _ _ _ _ _ _ _ _ _ (entries_exact zs notes ids cover)]
  exact ⟨fun ⟨h,g,f,u,v,w⟩ => ⟨g,f,u,v,h,w⟩,fun ⟨g,f,u,v,h,w⟩ => ⟨h,g,f,u,v,w⟩⟩

end Obligations.Audit.BookCitation
