import Audit.BookDefenceCases
namespace Obligations.Audit.BookDefence
open PluralObligation
open Account (ExternalEvent)
variable {n face : Nat} {G I : Type}

structure Data (I G : Type) where
  basic : I → Bool
  used : I → G → Bool
  accept : I → Bool
  reject : I → Bool
  confirmed : G → Bool
  excluded : G → Bool

def decode (d : Data I G) : Family I G :=
  ⟨fun i => d.basic i,fun i g => d.used i g,fun i => d.accept i,fun i => d.reject i,
    fun g => d.confirmed g,fun g => d.excluded g⟩

variable (d : Data I G) (rows : List I) (gs : List G)

def allowed (g : G) :=
  !d.excluded g && rows.all (fun i => !(d.accept i && d.used i g))

def decideFamily :=
  gs.all (fun g => !d.confirmed g || allowed d rows g) &&
  rows.all (fun i => !d.accept i || d.basic i) &&
  rows.all (fun i => !(d.reject i && d.basic i) ||
    gs.any (fun g => d.used i g && allowed d rows g))

private theorem impl (b : Bool) (p : Prop) :
    (b = false ∨ p) ↔ (b = true → p) := by cases b <;> simp

theorem allowed_iff (full : ∀ i, i ∈ rows) (g : G) :
    allowed d rows g = true ↔ available (decode d) g := by
  simp [allowed,available,decode,List.all_eq_true,full,impl]

theorem decision_iff (full : ∀ i, i ∈ rows) (allG : ∀ g, g ∈ gs) :
    decideFamily d rows gs = true ↔ ∃ s, fits (decode d) s := by
  rw [family_iff]
  simp only [decideFamily,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.any_eq_true,
    full,allG,allowed_iff d rows full, true_and,true_implies]
  simp only [constraints,decode]
  simp [and_assoc,or_assoc]
  simp [impl]

end Obligations.Audit.BookDefence
