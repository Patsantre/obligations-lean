import Audit.BookZeroBaseCase
namespace Obligations.Audit.BookZeroBase
open Damages CreditorConduct
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
variable {K P : Type} [DecidableEq K] [DecidableEq P]

variable {Act : Type} (f : File K P) (b : Option (Breach K P)) (cut known : Moment)
  (pay : K → Nat → Act)

def inconsistent (i : K) :=
  applicable f b cut known = true ∧ ∃ xs loss r o,
    f.entries cut known = .ok xs ∧ f.itemize xs cut known = .ok (loss,0) ∧ loss.net = 0 ∧
    CreditorConduct.select f.creditorConduct f.ref .allDamages cut = .ok (some r) ∧
    r.id = i ∧ cut.before r.throughTime = false ∧ r.order = some o ∧
    known.before o.known = false ∧ (o.base ≠ 0 ∨ o.remaining ≠ 0)

theorem observed (i : K) : audit f b cut known = some i ↔ inconsistent f b cut known i := by
  rw [issue]
  constructor
  · rintro ⟨h,xs,s,n,r,e,g,k,m,id⟩
    obtain ⟨z,rfl,inScope,o,a,v,ne⟩ := (visible ..).mp m
    exact ⟨h,xs,s,r,o,e,g,z,k,id,inScope,a,v,ne⟩
  rintro ⟨h,xs,s,r,o,e,g,z,k,id,inScope,a,v,ne⟩
  exact ⟨h,xs,s,0,r,e,g,k,(visible ..).mpr ⟨z,rfl,inScope,o,a,v,ne⟩,id⟩

theorem difference :
    strict f b cut known pay ≠ f.award b cut known pay ↔
      (∃ x, f.award b cut known pay = .ok x) ∧ ∃ i, inconsistent f b cut known i := by
  simp only [← observed]
  cases e : f.award b cut known pay <;> cases a : audit f b cut known <;> simp [strict,e,a]

theorem coherent (x : Award P Act) :
    strict f b cut known pay = .ok x ↔ f.award b cut known pay = .ok x ∧
      ∀ i, ¬ inconsistent f b cut known i := by
  simp only [exact,← observed]
  cases audit f b cut known <;> simp

end Obligations.Audit.BookZeroBase
