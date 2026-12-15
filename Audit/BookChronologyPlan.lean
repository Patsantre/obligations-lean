import Audit.BookChronologyPost
namespace Obligations.Audit.BookChronology
open Surety Security Consistency Composition SuretyConsistency
open Paragraphs RegistryIdentity BookReadings

structure Stages where
  payment : Assessment RepeatHistory Unit
  filing : Assessment FilingBounds Unit
  last : Option Nat

variable (s : Stages)
def refs (later : Bool) : Reference Unit Unit :=
  if later then ⟨⟨.security,11⟩,(),(),s.filing.cut,s.filing.knownThrough⟩
  else ⟨⟨.security,10⟩,(),(),s.payment.cut,s.payment.knownThrough⟩

def input : Assessment Unit Unit := ⟨(),s.filing.cut,s.filing.knownThrough,()⟩

def anchor (k : Slot (refs s)) : Paragraph :=
  match number (refs s) k with
  | ⟨.security,⟨10,_⟩⟩ => ⟨.security,10⟩
  | _ => ⟨.security,11⟩

theorem num (k : Slot (refs s)) : number (refs s) k = anchor s k := by
  obtain ⟨k,i,h⟩ := k
  subst k
  cases i <;> rfl

def setup (k : Slot (refs s)) : BookFiling.Setup (number (refs s) k) :=
  (num s k).symm ▸ (show BookFiling.Setup (anchor s k) from by
    unfold anchor
    split
    · exact ⟨PUnit.unit,s.payment.history⟩
    · exact ⟨PUnit.unit,s.filing.history⟩)

inductive Field where | credit | excess | repeated | surviving
abbrev Sheet := Field → Option Nat

def earlier (x : PaymentSplit) : Field → Option (Option Nat)
  | .credit => some (some x.creditedFromSurety)
  | .excess => some (some x.excess)
  | .repeated => some (some x.repeated)
  | .surviving => none

def later (n : Nat) : Field → Option (Option Nat)
  | .credit => some s.last
  | .surviving => some (some n)
  | _ => none

def plan : Plan (refs s) Unit Field (fun _ => Option Nat) where
  args k := (setup s k).args
  facts k _ := (setup s k).facts
  terms _ _ := ⟨none,.prohibited⟩
  active _ _ := true
  write i := by
    cases i
    · exact earlier
    · exact later s

def sheet (x : PaymentSplit) (n : Nat) : Sheet
  | .credit => some x.creditedFromSurety
  | .excess => some x.excess
  | .repeated => some x.repeated
  | .surviving => some n

def possible (r : Profile) (o : Sheet) :=
  ∃ rows, Witness (registry (refs s) (plan s) (fun _ => True)) (assess (input s) r) (o,rows)

theorem valid (r : Profile) (h : repeatModel.admissible s.payment) (g : filingModel.admissible s.filing) :
    validAt (refs s) (plan s) (input s) r := by
  intro i _
  constructor
  · cases i
    · exact h
    · exact g
  · intro x y _ _ eq
    cases i <;> change x = y at eq <;> rw [eq]

end Obligations.Audit.BookChronology
