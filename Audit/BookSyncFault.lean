import Audit.BookSyncExample
namespace Obligations.Audit.BookSync
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]
open Consistency Composition BookSetoffIntake
open BookPositive BookSemantic BookUnified BookLedger Versions Versions.Catalog
variable {I K : Type}

variable (zs : I → Desk.Form String B) (held : I → Bool) (keys : I → K)
  (docs : I → Evidence String T) (a : Input) (d : Int)
local notation "rows₀" => fun i => BookPositive.summarize (zs i) (held i)

def conflict (d : Int) (v : Option Row) := v.bind (mismatch (mainRow d))

def locate (ids : List I) :=
  firstHit (fun i => (conflict d (BookPositive.summarize (zs i) (held i))).map
    (fun why => (i,why))) ids

theorem sound (ids : List I) (i : I) (c : Clash) (h : locate zs held d ids = some (i,c)) :
    i ∈ ids ∧ ∃ x, BookPositive.summarize (zs i) (held i) = some x ∧
      Catalog.evidence (mainRow d) x c := by
  unfold locate at h
  have spec := hits (fun j => (conflict d (BookPositive.summarize (zs j) (held j))).map
    (fun why => (j,why))) ids
  rw [h] at spec
  obtain ⟨j,mem,eq⟩ := spec
  cases e : BookPositive.summarize (zs j) (held j) with
  | none => simp [e,conflict] at eq
  | some x =>
    have prop := mismatch_spec (mainRow d) x
    cases m : mismatch (mainRow d) x with
    | none => simp [e,conflict,m] at eq
    | some why =>
      simp [e,conflict,m] at eq
      rw [m] at prop
      obtain ⟨rfl,rfl⟩ := eq
      exact ⟨mem,x,e,prop⟩

theorem clear (ids : List I) (cover : ∀ i, i ∈ ids) (ok : BookPositive.archive zs held keys docs) :
    locate zs held d ids = none ↔ ∀ i, Desk.agrees (some (mainRow d))
      (BookPositive.summarize (zs i) (held i)) = true := by
  obtain ⟨rows,done,_⟩ := ((consistent_iff ..).mp ok).1
  constructor
  · intro h i
    unfold locate at h
    have spec := hits (fun j => (conflict d (BookPositive.summarize (zs j) (held j))).map
      (fun why => (j,why))) ids
    rw [h] at spec
    have no := spec i (cover i)
    dsimp only at done
    rw [done i] at no ⊢
    cases m : mismatch (mainRow d) (rows i) <;> simp [conflict,Desk.agrees,m] at no ⊢
  intro all
  cases h : locate zs held d ids with
  | none => rfl
  | some p =>
    obtain ⟨_,x,got,bad⟩ := sound _ _ _ _ p.1 p.2 h
    have matchRow := all p.1
    rw [got,Desk.agrees_exact] at matchRow
    exact (incompatible bad matchRow).elim

theorem diagnosis105 [DecidableEq K] (ha : BookSemantic.model.admissible a)
    (ids : List I) (cover : ∀ i, i ∈ ids) :
    solution zs held keys docs a d ↔
      checkLedger zs held keys docs a d ids = true ∧ locate zs held d ids = none := by
  rw [system_iff _ _ _ _ _ _ ha,ledger_exact _ _ _ _ _ ha _ ids cover]
  constructor
  · rintro ⟨ok,mem,t,all⟩
    exact ⟨⟨ok,(family105 _ _ _ _ _ ha _ ok).mpr ⟨mem,t⟩⟩,(clear _ _ _ _ _ _ cover ok).mpr all⟩
  rintro ⟨⟨ok,f⟩,no⟩
  obtain ⟨mem,t⟩ := (family105 _ _ _ _ _ ha _ ok).mp f
  exact ⟨ok,mem,t,(clear _ _ _ _ _ _ cover ok).mp no⟩

end Obligations.Audit.BookSync
