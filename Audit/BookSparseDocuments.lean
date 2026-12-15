import Audit.BookSparseRaw
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}

namespace Payments
open BookChronology SuretyConsistency Intake.OriginTrace Intake.OriginTrace.Capital
open Surety (PaymentSplit)
variable {T : Type}

open Surety
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


variable (xs : I → Raw Id Party T) (ids : List I)

def backed (es : I → Episode T) :=
  ∀ i, ∃ out a b n, produced (xs i) out a b n (es i)

def together105 (P B : Type) [DecidableEq P] [DecidableEq B] (k : Intake.Desk.Register) :=
  ∃ es, backed xs es ∧ compatible es P B k

def present := ids.all fun i => (parse (xs i)).isSome

theorem read_all (cover : ∀ i, i ∈ ids) (pass : present xs ids = true) (i : I) :
    (parse (xs i)).isSome = true := (List.all_eq_true.mp pass) i (cover i)

def recovered (cover : ∀ i, i ∈ ids) (pass : present xs ids = true) (i : I) :=
  (parse (xs i)).get (read_all xs ids cover pass i)

theorem read_exact (cover : ∀ i, i ∈ ids) (pass : present xs ids = true) :
    backed xs (recovered xs ids cover pass) := by
  intro i
  apply (parse_exact ..).mp
  exact (Option.some_get _).symm

variable [DecidableEq I] [DecidableEq T]
def verify (cover : ∀ i, i ∈ ids) : Option Bool :=
  if pass : present xs ids = true then some (check (recovered xs ids cover pass) ids)
  else none

theorem verify_exact (cover : ∀ i, i ∈ ids) (P B : Type) [DecidableEq P] [DecidableEq B]
    (k : Intake.Desk.Register) :
    verify xs ids cover = some true ↔ together105 xs P B k := by
  constructor
  · intro h
    unfold verify at h
    split at h
    · rename_i pass
      exact ⟨_,read_exact xs ids cover pass,(check105 _ ids cover P B k).mp (Option.some.inj h)⟩
    contradiction
  rintro ⟨es,ok,h⟩
  have eq (i) := (parse_exact ..).mpr (ok i)
  have pass : present xs ids = true :=
    List.all_eq_true.mpr (fun i _ => by simp [eq i])
  have same : recovered xs ids cover pass = es := by
    funext i
    exact Option.some.inj (((parse_exact ..).mpr (read_exact xs ids cover pass i)).symm.trans (eq i))
  rw [verify,dif_pos pass,same,(check105 _ ids cover P B k).mpr h]

theorem missing (cover : ∀ i, i ∈ ids) :
    verify xs ids cover = none ↔ ¬∃ es, backed xs es := by
  unfold verify
  split
  · rename_i pass
    simp [show ∃ es, backed xs es from ⟨_,read_exact xs ids cover pass⟩]
  rename_i fail
  refine ⟨fun _ h => fail ?_,fun _ => rfl⟩
  obtain ⟨es,ok⟩ := h
  exact List.all_eq_true.mpr fun i _ => by rw [(parse_exact ..).mpr (ok i)]; rfl
end Payments
end Obligations.Audit.BookFill.Sparse
