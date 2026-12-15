import Audit.ActFundingJoint

namespace Obligations.Audit.ActFunding
open Consistency Composition ActPaymentModel ActPayments CourtArchiveRealization
open CourtAwardParagraphs Damages
open ReturnCapacity (sum distinct)
open Surety (Moment)
variable {K P I T A : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]

variable (resolve : A → I) (a : Case K P I T) (ws : List (Wire K P A))
  (ids : List I) (times : List T) (cover : ∀ i, i ∈ ids) (all : ∀ t, t ∈ times)

def localCheck (i : I) :=
  let s := a.history.src i
  let es := events a i
  s.file.penalty.isNone && (ArchiveChanges.chain s es &&
  times.all fun t => ArchiveInputs.check (ArchiveChanges.view s es (dates a i t)) (dates a i t))

def timeline :=
  !a.knownThrough.before a.cut && ids.all fun i => localCheck a times i &&
    times.all fun t => !a.cut.before (dates a i t).cut && !a.knownThrough.before (dates a i t).known

def identityCheck :=
  ids.all fun i => ids.all fun j =>
    decide ((a.history.src i).file.ref = (a.history.src j).file.ref → i = j)

def audit :=
  timeline a ids times && (check resolve a (wires a ws) &&
    ((ids.all fun i => times.all (balanced resolve a ws i)) &&
      (clean resolve a ws && identityCheck a ids)))

theorem every {X : Type} (xs : List X) (full : ∀ x, x ∈ xs) (p : X → Bool) :
    xs.all p = true ↔ ∀ x, p x = true :=
  ⟨fun h x => List.all_eq_true.mp h x (full x), fun h => List.all_eq_true.mpr (fun x _ => h x)⟩

theorem none_iff {X : Type} (x : Option X) : x.isNone = true ↔ x = none := by
  cases x <;> simp

theorem timeline_iff : timeline a ids times = true ↔ valid a := by
  simp only [timeline,localCheck,Bool.and_eq_true,(show ∀ x : Bool, (!x) = true ↔ x = false by decide),every ids cover,every times all,
    none_iff,ArchiveInputs.check_iff,valid,ArchivePeriods.Ready,ActPaymentModel.visible]

theorem audit_iff : audit resolve a ws ids times = true ↔ sound resolve a ws := by
  simp only [audit,Bool.and_eq_true,timeline_iff a ids times cover all,every ids cover,every times all,
    identityCheck,decide_eq_true_eq,sound,separate]

theorem accepted (pass : audit resolve a ws ids times = true) :
    ∃ out, Witness (model resolve ws T) a out :=
  joint resolve ws a ((audit_iff resolve a ws ids times cover all).mp pass)

theorem clean_iff : clean resolve a ws = true ↔
    distinct ((parts (wires a ws)).map (index resolve)) := by
  unfold clean
  generalize (parts (wires a ws)).map (index resolve) = xs
  induction xs with
  | nil => simp [unique,distinct]
  | cons x xs ih => simp [unique,distinct,ih]

end Obligations.Audit.ActFunding
