import Audit.RegistryViewCopies
import Audit.SettlementPaths

namespace Obligations.Audit.GuaranteeViews
open Consistency Composition LocalVariants RegistryViews RegistrySearch SettlementPaths
open GuaranteeResponseConsistency.Liability (Account)
open VariantEnumeration (charge)

inductive Group where | source | allocation | balance
  deriving DecidableEq

abbrev App := Use Unit Unit (Bool × Bool) (fun _ => Nat)

variable (h : Account) (gross net : Nat) (a : Date)

/-- Две графы одного решения. Отдельно проверяем начальную сумму
для распределения и остаток перед следующим платежом. -/
def report (x : Nat × Nat) : Bool × Bool → Option Nat
  | (false,false) => some x.1
  | (true,true) => some x.2
  | _ => none

def apps : Group → App
  | .source => ⟨⟨.security,21⟩,PUnit.unit,fun _ => True,
      fun t => ⟨h,t.cut,t.knownThrough,()⟩,report⟩
  | .allocation => ⟨⟨.performance,14⟩,PUnit.unit,fun _ => True,
      fun t => pay gross t (min h.credited gross),
      fun _ p => if p = (false,false) then some gross else none⟩
  | .balance => ⟨⟨.termination,1⟩,PUnit.unit,fun _ => True,
      fun t => pay net t 0,
      fun x p => if p = (true,true) then some (x (.debt .first)) else none⟩

def clock (t : Date) := t.knownThrough.before t.cut = false

instance active (g : Group) : Decidable ((apps h gross net g).applies a) := by
  cases g <;> exact isTrue trivial

theorem valid (ok : clock a) (g) : validUse (apps h gross net g) a := by
  intro _
  have base : Valid (guarantor h) a := ⟨ok,trivial⟩
  cases g with
  | source => exact ⟨trivial,fun x y _ _ (eq : x = y) => congrArg report eq⟩
  | allocation => exact ⟨(SettlementPaths.valid _ gross h.credited a base .distribution trivial).1,
      fun _ _ _ _ _ => rfl⟩
  | balance =>
    refine ⟨(SettlementPaths.valid _ net 0 a base .discharge trivial).1,?_⟩
    intro x y _ _ eq
    change x = y at eq
    rw [eq]

def evidence (ok : clock a) : ∀ g, Evidence (apps h gross net g) a
  | .source => fun _ f => False.elim (Bool.noConfusion (show false = true from f))
  | .allocation => fun _ _ => ⟨_,dist gross h.credited a ok⟩
  | .balance => fun _ _ => ⟨_,SettlementPaths.final net 0 a ok⟩

def groups := [Group.source,.allocation,.balance]
def bits := [false,true]

def run (ok : clock a) :=
  RegistryViews.solve (V := fun _ => Nat) (apps h gross net) a (evidence h gross net a ok)
    groups bits bits (fun _ => 0)

def combined := RegistryViews.model (V := fun _ => Nat) (apps h gross net) clock

theorem verified (ok : clock a) :
    (run h gross net a ok).isSome = true ↔ ∃ out, Witness (combined h gross net) a out :=
  RegistryViews.solve_iff (V := fun _ => Nat) _ _ _ _ _ _ _
    (by intro g; cases g <;> decide) (by intro i; cases i <;> decide)
    (by intro k; cases k <;> decide) (valid h gross net a ok) _

def ledger (k : Bool) := if k then net else gross

theorem source_iff :
    Witness GuaranteeResponseConsistency.Liability.chargeModel ⟨h,a.cut,a.knownThrough,()⟩
      (gross,net) ↔ ∃ b, charge h b = (gross,net) := by
  rw [← VariantEnumeration.charges_iff]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (eq|eq)
    · exact ⟨false,eq.symm⟩
    exact ⟨true,eq.symm⟩
  rintro ⟨b,eq⟩
  cases b
  · exact Or.inl eq.symm
  exact Or.inr eq.symm

end Obligations.Audit.GuaranteeViews
