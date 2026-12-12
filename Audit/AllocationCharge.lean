import Audit.RedressProjection
import Audit.GuaranteeVariants

namespace Obligations.Audit.AllocationCharge
open Consistency Composition ParagraphSources Paragraphs AllocationSearch
open GuaranteeResponseConsistency.Liability IndependentGuarantee.GuarantorLiability
variable {I J : Type} [DecidableEq I]

def amounts (a : Account) :=
  let full := max a.interest a.sameDelayLoss + a.otherLoss
  let limited := min full (a.available.getD full)
  match a.conduct with
  | .absenceOfIntentProved => [limited]
  | .intentional | .absenceNotProvedInCourt => [full]
  | .unresolved => [limited,full]

theorem members (a : Assessment Account Unit) (v n : Nat) :
    Witness chargeModel a (v,n) ↔ v ∈ amounts a.history ∧ n = v - a.history.credited := by
  rw [GuaranteeVariants.charge_iff]
  obtain ⟨⟨i,d,o,l,c,p⟩,t,u,r⟩ := a
  cases c <;> simp [amounts] <;> exact Iff.rfl

def readings (a : Account) (shift : Nat) : List Nat :=
  ((amounts a).filter fun v => decide (shift + (v - a.credited) = v)).map (fun v => v - a.credited)

theorem readings_ok (a : Assessment Account Unit) (shift n : Nat) :
    n ∈ readings a.history shift ↔ Witness chargeModel a (shift+n,n) := by
  rw [members]
  simp only [readings,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨v,⟨m,eq⟩,rfl⟩
    rw [eq]
    exact ⟨m,rfl⟩
  · rintro ⟨m,eq⟩
    exact ⟨_,⟨m,by rw [← eq]⟩,eq.symm⟩

variable (ids : List I) (upper shift : I → Nat) (key : J → I)
def pin (i : I) (n : Nat) : Bounds I :=
  ⟨fun j => if j = i then n else 0,fun j => if j = i then n else upper j⟩

def rows (a : Assessment (J → Account) Unit) (j : J) :=
  (readings (a.history j) (shift (key j))).map (pin upper (key j))

def applications : Applications J (J → Account) Unit (I → Nat) where
  number _ := ⟨.security,21⟩
  part j := bookPart ⟨.security,21⟩ PUnit.unit ⟨fun hist => hist j,id⟩
    (fun x => (shift (key j) + x (key j),x (key j))) (fun _ => True)
  registered _ := (instanceAt ⟨.security,21⟩ PUnit.unit).registered

theorem coverage (js : List J) (a : Assessment (J → Account) Unit)
    (possible : Assessment (J → Account) Unit → (I → Nat) → Prop)
    (listed : ∀ j ∈ js, key j ∈ ids)
    (bound : ∀ x, possible a x → ∀ i ∈ ids, x i ≤ upper i) :
    AllocationRegistry.Coverage ids js (rows upper shift key a) (applications shift key) possible a := by
  intro j m x ok
  let k := key j
  let v : Assessment Account Unit := ⟨a.history j,a.cut,a.knownThrough,()⟩
  change (∃ b ∈ rows upper shift key a j, Fits ids b x) ↔
    (True → Witness chargeModel v (shift k + x k,x k))
  rw [true_implies,← readings_ok]
  constructor
  · rintro ⟨b,mem,fit⟩
    obtain ⟨n,mn,rfl⟩ := List.mem_map.mp mem
    have q := fit (key j) (listed j m)
    simp only [pin,if_true] at q
    have eq : x k = n := Nat.le_antisymm q.2 q.1
    rw [eq]
    exact mn
  · intro mem
    refine ⟨_,List.mem_map.mpr ⟨x k,mem,rfl⟩,?_⟩
    intro i mi
    by_cases h : i = k
    · subst i
      simp [pin,k]
    · simpa [pin,show i ≠ key j from h] using bound x ok i mi

end Obligations.Audit.AllocationCharge
