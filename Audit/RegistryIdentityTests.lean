import Audit.RegistryIdentityLedger

namespace Obligations.Audit.RegistryIdentityTests
open Consistency Composition RegistryIdentity Paragraphs RegistrySearch LocalVariants
open GuaranteeResponseConsistency.Liability (Account)

def moment : Surety.Moment := ⟨7,0⟩
def date : Assessment Unit Unit := ⟨(),moment,moment,()⟩
def ids := [false,true]

def refs (apart i : Bool) : Reference Bool Unit :=
  ⟨⟨.security,21⟩,apart && i,(),moment,moment⟩

variable (apart showNet : Bool)

theorem number_eq (s : Slot (refs apart)) : number (refs apart) s = ⟨.security,21⟩ := by
  obtain ⟨k,i,h⟩ := s
  subst k
  rfl

structure Setup (p : Paragraph) where
  args : (entry p).schema.Parameters
  facts : (instanceAt p args).History
  reading : (instanceAt p args).Reading

def account : Account := ⟨100,0,0,some 60,.unresolved,10⟩
def setup (s : Slot (refs apart)) : Setup (number (refs apart) s) :=
  (number_eq apart s).symm ▸ (⟨PUnit.unit,account,()⟩ : Setup ⟨.security,21⟩)

def data : Data (refs apart) Unit Unit Bool (fun _ => Nat) where
  args s := (setup apart s).args
  facts s _ := (setup apart s).facts
  reading s _ := (setup apart s).reading
  active i _ := !i || showNet
  write i x k := if i = k then some (if i then x.2 else x.1) else none

theorem valid (i) : validUse (row (refs apart) (data apart showNet) i) date := by
  intro _
  refine ⟨trivial,?_⟩
  intro x y _ _ eq
  change x = y at eq
  rw [eq]

def evidence (s : Slot (refs apart)) :
    Evidence (bundle (refs apart) (data apart showNet) date ids s) date := by
  intro _ f
  change fixed (number (refs apart) s) = true at f
  rw [number_eq] at f
  contradiction

def target (net : Nat) (k : Bool) : Nat := if k then net else 60

def errors (net : Nat) :=
  failures (refs apart) (data apart showNet) date ids ids (evidence apart showNet) (target net)

theorem exact (net : Nat) :
    errors apart showNet net = [] ↔ ∃ locals, Witness
      (model (refs apart) (data apart showNet) (fun _ => True)) date (target net,locals) :=
  ledger_iff _ _ _ _ _ (by intro i; cases i <;> decide) (valid apart showNet)
    _ (by intro i; cases i <;> decide) _ _

theorem checked :
    (errors false true 90).length = 1 ∧ errors true true 90 = [] ∧
    errors false true 50 = [] ∧ errors false false 90 = [] := ⟨rfl,rfl,rfl,rfl⟩

theorem distinctClaims :
    (¬ ∃ locals, Witness (model (refs false) (data false true) (fun _ => True))
      date (target 90,locals)) ∧
    (∃ locals, Witness (model (refs true) (data true true) (fun _ => True))
      date (target 90,locals)) := by
  refine ⟨fun h => ?_,(exact true true 90).mp checked.2.1⟩
  have n := checked.1
  rw [(exact false true 90).mpr h] at n
  contradiction

def compute :=
  solve (refs apart) (data apart showNet) date ids ids (evidence apart showNet) (fun _ => 0)

def observed := (compute apart showNet).map fun out =>
  (out.1 false,out.1 true,out.2 false,out.2 true)

theorem returned :
    observed false true = some (60,50,some (60,50),some (60,50)) ∧
    observed false false = some (60,0,some (60,50),none) := ⟨rfl,rfl⟩

def alias (revised later another : Bool) (i : Bool) : Reference Unit Bool :=
  ⟨if i then ⟨.performance,15⟩ else ⟨.notion,3⟩,(),i && another,
    if i && later then ⟨8,0⟩ else moment,
    if i && revised then ⟨10,0⟩ else ⟨9,0⟩⟩

def countGroups (revised later another : Bool) :=
  (groups (alias revised later another) [false,true,false]).length

theorem boundaries :
    countGroups false false false = 1 ∧ countGroups true false false = 2 ∧
    countGroups false true false = 2 ∧ countGroups false false true = 2 := ⟨rfl,rfl,rfl,rfl⟩

end Obligations.Audit.RegistryIdentityTests
