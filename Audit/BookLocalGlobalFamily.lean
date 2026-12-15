import Audit.BookLocalGlobalOperator
namespace Obligations.Audit.BookLocalGlobal
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
open BookHelly
variable {H R O : Type} (parts : Paragraph → Family.Part H R O)
  (domain : Assessment H R → Prop) (possible : Assessment H R → O → Prop)
  (a : Assessment H R)

local notation "Out" => Subtype (possible a)
local notation "F" => Family.model parts domain possible

def obey (p : Paragraph) (o : Out) :=
  (parts p).applies a → Witness (parts p).localModel ((parts p).inputs a) ((parts p).outcome o.val)
local notation "P" => obey parts possible a

theorem all_iff :
    (∃ o, Witness F a o) ↔ ∃ o : Out, ∀ i, P i o := by
  constructor
  · rintro ⟨o,h⟩
    obtain ⟨ok,u⟩ := (Family.witness_iff ..).mp h
    exact ⟨⟨o,ok⟩,u⟩
  rintro ⟨o,h⟩
  exact ⟨o.val,(Family.witness_iff ..).mpr ⟨o.property,h⟩⟩

theorem local_iff :
    twoSuffice P ↔ Nonempty (Out) ∧ ∃ op, stable P op :=
  characterization P ParagraphReview.paragraphs ParagraphReview.covers

theorem exact (merge : ∃ op, stable P op) :
    (∃ o, Witness F a o) ↔ pairs P := by
  rw [all_iff]
  constructor
  · rintro ⟨o,h⟩ i j
    exact ⟨o,h i,h j⟩
  intro h
  let p : Paragraph := ⟨.notion,0⟩
  have ok := (local_iff parts possible a).mpr ⟨⟨(h p p).choose⟩,merge⟩
  obtain ⟨o,u⟩ := ok (fun _ => True) (fun i _ j _ => h i j)
  exact ⟨o,fun i => u i trivial⟩

theorem joint (merge : ∀ a, domain a → ∃ op, stable (obey parts possible a) op) :
    JointlyRealizable F ↔ ∀ a, domain a → pairs (obey parts possible a) := by
  constructor
  · intro h b hb
    exact (exact _ _ _ _ (merge b hb)).mp (h b hb)
  intro h b hb
  exact (exact _ _ _ _ (merge b hb)).mpr (h b hb)

theorem diagnose (failure : ¬ ∃ o, Witness F a o) (ok : pairs P) :
    ∃ x y z : Out, ¬ ∃ w, ∀ i, majority P x y z i → P i w := by
  apply Classical.byContradiction
  intro bad
  have h (x y z : Out) : ∃ w, ∀ i, majority P x y z i → P i w :=
    Classical.byContradiction fun e => bad ⟨x,y,z,e⟩
  exact failure ((exact parts domain possible a
    ⟨fun x y z => (h x y z).choose,fun i x y z => (h x y z).choose_spec i⟩).mpr ok)

end Obligations.Audit.BookLocalGlobal
