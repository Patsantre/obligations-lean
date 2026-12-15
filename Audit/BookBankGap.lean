import Audit.BookPinsScope
namespace Obligations.Audit.BookBankGap
open Consistency Composition Paragraphs RegistryIdentity BookReadings
open IndependentGuarantee.BeneficiaryLiability (Shares)
open GuaranteeResponseConsistency.Liability
open Surety (Moment)

structure Case where
  loss : GuaranteeLossConsistency.History
  charge : Account
  cut : Moment
  known : Moment
  clock : known.before cut = false
  admissible : GuaranteeLossConsistency.model.admissible ⟨loss,cut,known,()⟩

variable (c : Case)
def losses : Assessment GuaranteeLossConsistency.History Unit := ⟨c.loss,c.cut,c.known,()⟩
def charges : Assessment Account Unit := ⟨c.charge,c.cut,c.known,()⟩
def input : Assessment Unit Unit := ⟨(),c.cut,c.known,()⟩

def refs (i : Bool) : Reference Unit Unit :=
  ⟨if i then ⟨.security,21⟩ else ⟨.security,19⟩,(),(),c.cut,c.known⟩

structure Setup (p : Paragraph) where
  args : (entry p).schema.Parameters
  facts : (instanceAt p args).History

def anchor (s : Slot (refs c)) : Paragraph :=
  match number (refs c) s with
  | ⟨.security,⟨19,_⟩⟩ => ⟨.security,19⟩
  | _ => ⟨.security,21⟩

theorem num (s : Slot (refs c)) : number (refs c) s = anchor c s := by
  obtain ⟨k,i,h⟩ := s
  subst k
  cases i <;> rfl

def setup (s : Slot (refs c)) : Setup (number (refs c) s) :=
  (num c s).symm ▸ (show Setup (anchor c s) from by
    unfold anchor
    split
    · exact ⟨PUnit.unit,c.loss⟩
    · exact ⟨PUnit.unit,c.charge⟩)

inductive Field where | bank | principal | surety | gross | balance
  deriving DecidableEq

def allocation (s : Shares) : Field → Option Int
  | .bank => some s.bank
  | .principal => some s.principal
  | .surety => some s.surety
  | _ => none

variable (observed : Option Int)
def liability (v : Nat × Nat) : Field → Option Int
  | .bank => observed.map (fun difference => difference + v.2)
  | .gross => some v.1
  | .balance => some v.2
  | _ => none

def plan : Plan (refs c) Unit Field (fun _ => Int) where
  args s := (setup c s).args
  facts s _ := (setup c s).facts
  terms _ _ := ⟨none,.prohibited⟩
  active _ _ := true
  write i := by
    cases i
    · exact allocation
    · exact liability observed

abbrev book := data (refs c) (plan c observed)

theorem valid (r : Profile) : validAt (refs c) (plan c observed) (input c) r := by
  intro i _
  constructor
  · cases i
    · exact c.admissible
    · trivial
  · intro x y _ _ eq
    cases i <;> change x = y at eq <;> rw [eq]

def sheet (s : Shares) (v : Nat × Nat) : Field → Int
  | .bank => s.bank
  | .principal => s.principal
  | .surety => s.surety
  | .gross => v.1
  | .balance => v.2

def matchesReport (s : Shares) (v : Nat × Nat) :=
  ∀ difference, observed = some difference → (s.bank : Int) - v.2 = difference

def possible (r : Profile) (o : Field → Int) :=
  ∃ x, Witness (registry (refs c) (plan c observed) (fun _ => True)) (assess (input c) r) (o,x)

end Obligations.Audit.BookBankGap
