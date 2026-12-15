import Audit.BookReconcileEvidence
namespace Obligations.Audit.BookReconcile
open BookCascade BookImpute BookQuota
open BookRefund (numbers)
open BookApportion (Amounts distinct uniqueNames)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable (f : File) (ds : List Note)

theorem ambiguous (ok : wellFormed f.steps) :
    classify f ds = .ambiguous ↔ ∃ x y, consistent f ds x ∧ consistent f ds y ∧ x ≠ y := by
  constructor
  · intro a
    have ex : ∃ x, consistent f ds x := by
      apply Classical.byContradiction
      intro ne
      have q := (conflict _ _ ok).mpr ne
      rw [a] at q
      contradiction
    obtain ⟨x,h⟩ := ex
    apply Classical.byContradiction
    intro no
    have u : ∀ y, consistent f ds y → x = y := by
      intro y m
      exact Classical.byContradiction fun ne => no ⟨x,y,h,m,ne⟩
    have q := (unique f ds ok).mpr ⟨x,h,u⟩
    rw [a] at q
    contradiction
  rintro ⟨x,y,h,g,ne⟩
  cases e : classify f ds with
  | conflict => exact False.elim ((conflict _ _ ok).mp e ⟨_,h⟩)
  | unique =>
    obtain ⟨z,_,u⟩ := (unique _ _ ok).mp e
    exact False.elim (ne ((u _ h).symm.trans (u _ g)))
  | ambiguous => rfl

def validFile :=
  distinct f.names ∧ distinct (numbers (BookCascade.wires f.steps)) ∧ wellFormed f.steps ∧
  ∀ s ∈ f.steps, ∀ i ∈ keys s.groups, i ∈ f.names

def validCheck :=
  uniqueNames f.names && uniqueNames (numbers (BookCascade.wires f.steps)) &&
    f.steps.all (fun s => uniqueNames (keys s.groups) &&
      (keys s.groups).all (fun i => decide (i ∈ f.names)))

theorem valid_exact : validCheck f = true ↔ validFile f := by
  simp only [validCheck,validFile,wellFormed,List.all_eq_true,Bool.and_eq_true,
    BookApportion.names,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,b⟩,g⟩
    exact ⟨a,b,fun s m => (g s m).1,fun s m => (g s m).2⟩
  rintro ⟨a,b,g,h⟩
  exact ⟨⟨a,b⟩,fun s m => ⟨g s m,h s m⟩⟩

def review : Option Verdict :=
  if validCheck f then some (classify f ds) else none

theorem invalid : review f ds = none ↔ ¬validFile f := by
  rw [review,← valid_exact]
  split <;> simp_all

end Obligations.Audit.BookReconcile
