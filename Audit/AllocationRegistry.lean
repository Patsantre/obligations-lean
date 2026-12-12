import Audit.AllocationSearch
import Audit.ParagraphSources

namespace Obligations.Audit.AllocationRegistry
open Consistency Composition ParagraphSources AllocationSearch
open ReturnCapacity (sum distinct)
variable {I J H R : Type} [DecidableEq I]
variable (ids : List I) (total : Nat) (base : Bounds I) (js : List J) (rows : J → List (Bounds I))
    (apps : Applications J H R (I → Nat)) (domain : Assessment H R → Prop)
    (possible : Assessment H R → (I → Nat) → Prop) (a : Assessment H R)

/-- Представление проверяется только на планах, допускаемых общим балансом. -/
def Coverage := ∀ j ∈ js, ∀ x, possible a x →
  ((∃ b ∈ rows j, Fits ids b x) ↔
    ((apps.part j).applies a →
      Witness (apps.part j).localModel ((apps.part j).inputs a) ((apps.part j).outcome x)))

def Valid := ∀ x, possible a x ↔ Fits ids base x ∧ sum x ids = total

theorem joint (all : ∀ j, (apps.part j).applies a → j ∈ js)
    (legal : Valid ids total base possible a)
    (covered : Coverage ids js rows apps possible a) (x : I → Nat) :
    Witness (Family.model apps.atParagraph domain possible) a x ↔
      Fits ids base x ∧ sum x ids = total ∧ Admits ids rows js x := by
  rw [apps.witness_iff,Family.witness_iff]
  constructor
  · rintro ⟨ok,localOk⟩
    obtain ⟨l,r⟩ := (legal x).mp ok
    exact ⟨l,r,fun j m => (covered j m x ok).mpr (localOk j)⟩
  · rintro ⟨l,r,pass⟩
    have ok := (legal x).mpr ⟨l,r⟩
    exact ⟨ok,fun j active => (covered j (all j active) x ok).mp (pass j (all j active)) active⟩

theorem found (d : distinct ids) (all : ∀ j, (apps.part j).applies a → j ∈ js)
    (legal : Valid ids total base possible a)
    (covered : Coverage ids js rows apps possible a)
    (x : I → Nat) (m : x ∈ search ids total rows js base) :
    Witness (Family.model apps.atParagraph domain possible) a x :=
  (joint ids total base js rows apps domain possible a all legal covered x).mpr
    (sound ids total rows d js base x m)

theorem exact (d : distinct ids) (all : ∀ j, (apps.part j).applies a → j ∈ js)
    (legal : Valid ids total base possible a)
    (covered : Coverage ids js rows apps possible a) :
    (∃ x, x ∈ search ids total rows js base) ↔
      ∃ x, Witness (Family.model apps.atParagraph domain possible) a x := by
  constructor
  · rintro ⟨x,m⟩
    exact ⟨x,found _ _ _ _ _ _ _ _ _ d all legal covered x m⟩
  · rintro ⟨x,w⟩
    obtain ⟨b,eq,ok⟩ := (joint _ _ _ _ _ _ _ _ _ all legal covered x).mp w
    exact complete ids total rows js base x b eq ok

end Obligations.Audit.AllocationRegistry
