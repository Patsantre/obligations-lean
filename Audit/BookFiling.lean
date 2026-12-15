import Audit.BookPinsScope
import Audit.SuretyConsistency

namespace Obligations.Audit.BookFiling
open Consistency Composition Paragraphs RegistryIdentity BookReadings SuretyConsistency
open Surety (Moment PaymentSplit splitPayment)

structure Case where
  payment : RepeatHistory
  ordered : payment.afterDebtor ≤ payment.beforeDebtor
  lower : Nat
  upper : Nat
  concurrent : Nat
  bounds : lower ≤ upper
  cut : Moment
  known : Moment
  clock : known.before cut = false

variable (c : Case)
def evidence : FilingBounds := ⟨c.payment.afterDebtor,c.lower,c.upper,c.concurrent⟩
def split := splitPayment c.payment.cash c.payment.beforeDebtor c.payment.afterDebtor
def filed : Assessment FilingBounds Unit := ⟨evidence c,c.cut,c.known,()⟩
def paid : Assessment RepeatHistory Unit := ⟨c.payment,c.cut,c.known,()⟩
def input : Assessment Unit Unit := ⟨(),c.cut,c.known,()⟩

inductive Tag where | repeatPayment | amount | net

def refs (t : Tag) : Reference Unit Unit :=
  ⟨match t with
    | .repeatPayment => ⟨.security,10⟩
    | .amount | .net => ⟨.security,11⟩,(),(),c.cut,c.known⟩

structure Setup (p : Paragraph) where
  args : (entry p).schema.Parameters
  facts : (instanceAt p args).History

def anchor (s : Slot (refs c)) : Paragraph :=
  match number (refs c) s with
  | ⟨.security,⟨10,_⟩⟩ => ⟨.security,10⟩
  | _ => ⟨.security,11⟩

theorem num (s : Slot (refs c)) : number (refs c) s = anchor c s := by
  obtain ⟨k,i,h⟩ := s
  subst k
  cases i <;> rfl

def setup (s : Slot (refs c)) : Setup (number (refs c) s) :=
  (num c s).symm ▸ (show Setup (anchor c s) from by
    unfold anchor
    split
    · exact ⟨PUnit.unit,c.payment⟩
    · exact ⟨PUnit.unit,evidence c⟩)

inductive Field where | credit | excess | filedAmount | remaining
  deriving DecidableEq

def allocation (x : PaymentSplit) : Field → Option Nat
  | .credit => some x.creditedFromSurety
  | .excess => some x.excess
  | _ => none

def limit (n : Nat) : Field → Option Nat
  | .credit => some (min c.payment.cash n)
  | .filedAmount => some n
  | _ => none

def net (n : Nat) : Field → Option Nat
  | .excess => some (c.payment.cash - n)
  | .remaining => some (n - c.payment.cash)
  | _ => none

def plan : Plan (refs c) Unit Field (fun _ => Nat) where
  args s := (setup c s).args
  facts s _ := (setup c s).facts
  terms _ _ := ⟨none,.prohibited⟩
  active _ _ := true
  write i := by
    cases i
    · exact allocation
    · exact limit c
    · exact net c

abbrev book := data (refs c) (plan c)

theorem valid (r : Profile) : validAt (refs c) (plan c) (input c) r := by
  intro i _
  constructor
  · cases i
    · exact c.ordered
    · exact c.bounds
    · exact c.bounds
  · intro x y _ _ eq
    cases i <;> change x = y at eq <;> rw [eq]

end Obligations.Audit.BookFiling
