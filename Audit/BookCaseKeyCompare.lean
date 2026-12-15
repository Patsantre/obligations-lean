import Audit.BookCaseKeyDifference
namespace Obligations.Audit.BookCaseKey
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]
open Consistency Composition BookSetoffIntake
open BookPositive BookSemantic BookUnified BookLedger Versions Versions.Catalog
variable {I K : Type}
open IndependentGuarantee.BeneficiaryLiability (Shares)
open BookSync (mainRow readSheet legal hearingOf lossOf effects)
variable (zs : I → Desk.Form String B) (held : I → Bool) (keys : I → K)
  (docs : I → Evidence String T) (a : Input) (d : Int)

inductive Verdict (I : Type) where
  | rejected
  | common
  | split (i j : Option I) (c : Clash)

variable [DecidableEq K]

def compareCases (ids : List I) : Verdict I :=
  if check zs held keys docs a d ids then
    match Catalog.diagnose (fun i => (inputs zs held d i).getD (mainRow d)) (withBase ids) with
    | none => .common
    | some (i,j,c) => .split i j c
  else .rejected

theorem compare105 (ha : BookSemantic.model.admissible a) (ids : List I) (cover : ∀ i, i ∈ ids) :
    match compareCases zs held keys docs a d ids with
    | .rejected => ¬full zs held keys docs a d ∧ ¬BookSync.full zs held keys docs a d
    | .common => full zs held keys docs a d ∧ BookSync.full zs held keys docs a d
    | .split i j c => full zs held keys docs a d ∧ ¬BookSync.full zs held keys docs a d ∧
        explains (inputs zs held d) (includeBase (byFile zs)) i j c := by
  unfold compareCases
  by_cases yes : check zs held keys docs a d ids = true
  · rw [if_pos yes]
    have good := (check105 _ _ _ _ _ _ ha ids cover).mp yes
    have ok := (full_iff _ _ _ _ _ _ ha).mp good
    obtain ⟨rs,read,pairs⟩ := observed _ _ _ _ _ _ ok
    have eq : (fun i => (inputs zs held d i).getD (mainRow d)) = rs := by
      funext i
      rw [read i]
      rfl
    rw [eq]
    have all (i : Option I) : i ∈ withBase ids := by cases i <;> simp [withBase,cover]
    have spec := Catalog.diagnosis rs (withBase ids)
    cases e : Catalog.diagnose rs (withBase ids) with
    | none =>
      rw [e] at spec
      exact ⟨good,(prior _ _ _ _ _ _ ha).mpr ((original_iff _ _ _ _ _ _ ok rs read).mpr
        (fun i j => spec i (all i) j (all j)))⟩
    | some p =>
      obtain ⟨i,j,c⟩ := p
      rw [e] at spec
      have why : explains (inputs zs held d) (includeBase (byFile zs)) i j c :=
        ⟨rs i,rs j,read i,read j,spec.2.2,reason _ _ _ _ _ (pairs i j) spec.2.2⟩
      exact ⟨good,(difference105 _ _ _ _ _ _ ha good).mpr ⟨i,j,c,why⟩,why⟩
  rw [if_neg yes]
  have bad := mt (check105 _ _ _ _ _ _ ha ids cover).mpr yes
  exact ⟨bad,mt (preserves _ _ _ _ _ _ ha) bad⟩

end Obligations.Audit.BookCaseKey
