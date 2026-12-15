import Audit.BookSparseClosure
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}

namespace Payments
open BookChronology SuretyConsistency Intake.OriginTrace Intake.OriginTrace.Capital
open Surety (PaymentSplit)
variable {T : Type}

variable [DecidableEq I] [DecidableEq T] (es : I → Episode T) (ids : List I)

theorem transit (all : ∀ i, i ∈ ids) (ks : List I) (k : I) (m : k ∈ ks) (i j : I)
    (a : closure es ids ks i k = true) (b : closure es ids ks k j = true) :
    closure es ids ks i j = true := by
  induction ks generalizing i j with
  | nil => contradiction
  | cons z zs ih =>
    rw [grow _ _ all] at a b ⊢
    rcases List.mem_cons.mp m with e|tail
    · subst z
      exact .inl ⟨a.elim And.left id,b.elim And.right id⟩
    rcases a with ⟨iz,zk⟩|ik <;> rcases b with ⟨kz,zj⟩|kj
    · exact .inl ⟨iz,zj⟩
    · exact .inl ⟨iz,ih tail z j zk kj⟩
    · exact .inl ⟨ih tail i z ik kz,zj⟩
    exact .inr (ih tail i j ik kj)

theorem included (all : ∀ i, i ∈ ids) (ks : List I) (i j : I) (h : edge es i j) :
    closure es ids ks i j = true := by
  induction ks with
  | nil => exact (link_exact ..).mpr h
  | cons k ks ih => exact (grow _ _ all ..).mpr (.inr ih)

theorem path (all : ∀ i, i ∈ ids) (ks : List I) (i j : I)
    (h : closure es ids ks i j = true) : Joined (edge es) i j := by
  induction ks generalizing i j with
  | nil => exact .direct ((link_exact ..).mp h)
  | cons k ks ih =>
    rcases (grow _ _ all ..).mp h with ⟨a,b⟩|e
    · exact .step (ih i k a) (ih k j b)
    exact ih i j e

theorem reach (all : ∀ i, i ∈ ids) (i j : I) :
    closure es ids ids i j = true ↔ Joined (edge es) i j := by
  refine ⟨path _ _ all _ _ _,?_⟩
  intro p
  have two : closure es ids ids i j = true ∧ closure es ids ids j i = true := by
    induction p with
    | self i => exact ⟨included _ _ all _ _ _ (.inl rfl),included _ _ all _ _ _ (.inl rfl)⟩
    | direct e =>
      exact ⟨included _ _ all _ _ _ e,included _ _ all _ _ _
        (e.elim (fun h => .inl h.symm) (fun h => .inr h.symm))⟩
    | reverse _ ih => exact ih.symm
    | step _ _ a b =>
      exact ⟨transit _ _ all _ _ (all _) _ _ a.1 b.1,transit _ _ all _ _ (all _) _ _ b.2 a.2⟩
  exact two.1
end Payments
end Obligations.Audit.BookFill.Sparse
