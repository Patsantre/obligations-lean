import Audit.PaymentKnowledgeRegistry

namespace Obligations.Audit.PaymentKnowledgeRegistry
open Consistency Composition RegistryIdentity RegistryEvidence PaymentKnowledge
open SettlementPaths SettlementSeries LocalVariants Paragraphs
variable {I J : Type} [DecidableEq I] [DecidableEq J]
  (xs : Archive I) (n : I → Option Nat) (who : J → I) (whenAt : J → Date)
  (a : Date)

variable (past : ∀ j, inside a (whenAt j))

theorem ready (j : J) :
    validUse (row (refs who whenAt) (book n who whenAt) j) (assessment xs a) := by
  intro _
  constructor
  · change PaymentDischargeConsistency.settlement.admissible
      (inputs _ (book n who whenAt) (assessment xs a) (index (refs who whenAt) j))
    rw [aligned]
    exact ⟨(past j).2,by simp [pay,PaymentAllocation.Amounts.total]; exact Nat.min_le_right ..,
      Nat.min_le_right ..⟩
  intro x y _ _ eq
  change x = y at eq
  rw [eq]

theorem accept (j : J) :
    accepts (row (refs who whenAt) (book n who whenAt) j) (assessment xs a) (net xs n who whenAt) := by
  intro active
  have on : (n (who j)).isSome = true := active
  cases h : n (who j) with
  | none => rw [h] at on; contradiction
  | some debt =>
    let cash := paid xs (whenAt j) (who j)
    refine ⟨settled debt cash,?_,?_⟩
    · change Witness PaymentDischargeConsistency.settlement
        (inputs _ (book n who whenAt) (assessment xs a) (index (refs who whenAt) j)) _
      rw [aligned,h]
      exact SettlementPaths.final debt cash _ (past j).2
    intro k v hit
    change (if j = k then some (some (settled debt cash (.debt .first))) else none) = some v at hit
    split at hit <;> try contradiction
    rename_i same
    subst k
    unfold net
    rw [h]
    exact Option.some.inj hit

def registry :=
  RegistryIdentity.model (refs who whenAt) (book n who whenAt)
    (fun t => (∀ j, inside (⟨(),t.cut,t.knownThrough,()⟩ : Date) (whenAt j)) ∧
      t.knownThrough.before t.cut = false ∧
      PaymentKnowledge.valid [] t.history ⟨(),t.cut,t.knownThrough,()⟩)

theorem exists_rows :
    ∃ locals, Witness (registry n who whenAt) (assessment xs a) (net xs n who whenAt,locals) := by
  apply (RegistryIdentity.reduced (refs who whenAt) (book n who whenAt) _ _
    (ready xs n who whenAt a past) _).mpr
  refine ⟨(RegistryModel.witness_iff ..).mpr (accept xs n who whenAt a past),?_⟩
  intro s _ f
  rw [num] at f
  contradiction

theorem joint : JointlyRealizable (registry n who whenAt) := by
  intro t h
  obtain ⟨locals,w⟩ := exists_rows t.history n who whenAt ⟨(),t.cut,t.knownThrough,()⟩ h.1
  exact ⟨(_,locals),w⟩

theorem linked (old : List Receipt) (rs : I → SettlementReview.Record)
    (out : Outputs xs rs n) (w : Witness (history old xs rs n) a out) :
    ∃ locals, Witness (registry n who whenAt) (assessment xs a)
      ((fun j => (out (who j) (whenAt j)).1 .closing),locals) := by
  have eq : (fun j => (out (who j) (whenAt j)).1 .closing) = net xs n who whenAt := by
    funext j
    rw [PaymentKnowledge.determined old xs rs n a out w _ _ (past j)]
    rfl
  rw [eq]
  exact exists_rows xs n who whenAt a past

end Obligations.Audit.PaymentKnowledgeRegistry
