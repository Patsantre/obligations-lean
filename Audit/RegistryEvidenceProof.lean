import Audit.RegistryEvidence

namespace Obligations.Audit.RegistryEvidence
open Consistency Composition RegistryIdentity LocalVariants
open Surety (Moment)
open DatedObservations (le_trans)
variable {I C E A R K : Type} {V : K → Type}
variable (event : A → Moment) (refs : I → Reference C E)
  (d : Data refs (File A) R K V) (domain : Assessment (File A) R → Prop)
  (a b : Assessment (File A) R) (eq : agrees event refs a b)

theorem activity (i : I) :
    (bounded event refs d).active i a = (bounded event refs d).active i b := by
  simp only [bounded,localDate,eq.1,eq.2]

theorem sameInputs (s : Slot refs) :
    inputs refs (bounded event refs d) a s = inputs refs (bounded event refs d) b s := by
  simp only [inputs,bounded,eq.1,eq.2]

theorem valid (i : I) :
    validUse (row refs (bounded event refs d) i) a ↔
      validUse (row refs (bounded event refs d) i) b := by
  simp only [validUse,row,activity event refs d a b eq,sameInputs event refs d a b eq]

theorem gap (i : I) (c : (localAt refs (bounded event refs d) (index refs i)).Claim) :
    (model refs (bounded event refs d) domain).gap a ⟨i,c⟩ ↔
      (model refs (bounded event refs d) domain).gap b ⟨i,c⟩ := by
  rw [RegistryIdentity.gap,RegistryIdentity.gap,activity event refs d a b eq,
    sameInputs event refs d a b eq]

theorem outcome (out : Result refs (bounded event refs d)) :
    Witness (model refs (bounded event refs d) domain) a out ↔
      Witness (model refs (bounded event refs d) domain) b out := by
  rw [RegistryIdentity.witness,RegistryIdentity.witness]
  have active (i) := activity event refs d a b eq i
  have data (s) := sameInputs event refs d a b eq s
  simp only [Witness,RegistryModel.model,coherent,row,active,data]

theorem late (doc : Notice A) (ok : within refs a)
    (after : a.cut.before (event doc.body) = true ∨ a.knownThrough.before doc.received = true)
    (out : Result refs (bounded event refs d)) :
    Witness (model refs (bounded event refs d) domain) a out ↔
      Witness (model refs (bounded event refs d) domain) {a with history := doc :: a.history} out :=
  outcome event refs d domain a _ (unchanged event refs a doc ok after) out

theorem ledger (o : ParagraphFields.Outcome K V) :
    (∃ locals, Witness (model refs (bounded event refs d) domain) a (o,locals)) ↔
      ∃ locals, Witness (model refs (bounded event refs d) domain) b (o,locals) :=
  exists_congr fun _ => outcome event refs d domain a b eq _

end Obligations.Audit.RegistryEvidence
