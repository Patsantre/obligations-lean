import Audit.BookCaseKeySeparation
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

def different (u v : Ref) : Clash → Prop
  | .award .. => u.court ≠ v.court
  | .bank .. => u.bank ≠ v.bank

def explains (f : I → Option Row) (refs : I → Ref) (i j : I) (why : Clash) :=
  ∃ x y, f i = some x ∧ f j = some y ∧ Catalog.evidence x y why ∧ different (refs i) (refs j) why

theorem reason (u v : Ref) (x y : Row) (why : Clash)
    (h : agree u x v y) (bad : Catalog.evidence x y why) : different u v why := by
  cases why with
  | award a b =>
    exact fun eq => bad.2.2.2 (h.1 (Prod.ext eq bad.1) a b bad.2.1 bad.2.2.1)
  | bank a b =>
    exact fun eq => bad.2.2.2 (h.2 (Prod.ext eq bad.1) a b bad.2.1 bad.2.2.1)

theorem observed (ok : criterion zs held keys docs a d (byFile zs)) :
    ∃ rows, (∀ i, inputs zs held d i = some (rows i)) ∧
      consistent (includeBase (byFile zs)) rows := by
  obtain ⟨_,_,_,_,rs,read,pairs⟩ := ok
  exact ⟨BookSync.extend (mainRow d) rs,by rintro (_|i); exact rfl; exact read i,pairs⟩

theorem original_iff (ok : criterion zs held keys docs a d (byFile zs)) (rs : Option I → Row)
    (read : ∀ i, inputs zs held d i = some (rs i)) :
    criterion zs held keys docs a d byFacts ↔ ∀ i j, compatibleRows (rs i) (rs j) := by
  have eq : (includeBase (byFacts (I := I))) = fun _ => primary := by funext i; cases i <;> rfl
  constructor
  · rintro ⟨_,_,_,_,xs,done,pairs⟩
    have e : rs = BookSync.extend (mainRow d) xs := by
      funext j
      cases j with
      | none => exact (Option.some.inj (read none)).symm
      | some i => exact Option.some.inj ((read (some i)).symm.trans (done i))
    rw [e]
    rw [eq] at pairs
    exact fun i j => (same ..).mp (pairs i j)
  intro pairs
  have e : BookSync.extend (mainRow d) (fun i => rs (some i)) = rs := by
    funext i
    cases i
    · exact Option.some.inj (read none)
    rfl
  refine ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,fun i => rs (some i),fun i => read (some i),?_⟩
  rw [e,eq]
  exact fun i j => weaken _ _ _ _ (pairs i j)

theorem difference105 (ha : BookSemantic.model.admissible a) (good : full zs held keys docs a d) :
    ¬BookSync.full zs held keys docs a d ↔
      ∃ i j c, explains (inputs zs held d) (includeBase (byFile zs)) i j c := by
  have ok := (full_iff _ _ _ _ _ _ ha).mp good
  obtain ⟨rs,read,pairs⟩ := observed _ _ _ _ _ _ ok
  rw [prior _ _ _ _ _ _ ha,original_iff _ _ _ _ _ _ ok rs read]
  constructor
  · intro bad
    apply Classical.byContradiction
    intro no
    apply bad
    intro i j
    have spec := mismatch_spec (rs i) (rs j)
    cases e : mismatch (rs i) (rs j) <;> rw [e] at spec
    · exact spec
    exact (no ⟨i,j,_,rs i,rs j,read i,read j,spec,reason _ _ _ _ _ (pairs i j) spec⟩).elim
  rintro ⟨i,j,c,x,y,h,g,bad,_⟩ all
  rw [read i] at h
  rw [read j] at g
  cases h; cases g
  exact incompatible bad (all i j)

end Obligations.Audit.BookCaseKey
