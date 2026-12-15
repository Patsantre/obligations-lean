import Audit.BookCoherenceGrid
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

inductive Axis where
  | award | bank | gross | net
  deriving DecidableEq

def kind : Axis → Topic
  | .award => .penalty
  | .bank => .distribution
  | .gross | .net => .liability

def encode : Option Nat → Nat
  | none => 0
  | some n => n+1

theorem encoded_eq {x y : Option Nat} (e : encode x = encode y) : x = y := by
  cases x <;> cases y <;> simp [encode] at e ⊢
  exact e

def value (b : Inputs) (t : Choice) : Axis → Nat
  | .award => encode b.penalty
  | .bank => t.bankPart
  | .gross => t.fee.1
  | .net => t.fee.2

def meet (x y : Choice) : Choice :=
  ⟨min x.bankPart y.bankPart,min x.fee.1 y.fee.1,min x.fee.2 y.fee.2⟩

theorem value_meet (b : Inputs) (x y : Choice) (k : Axis) :
    value b (meet x y) k = min (value b x k) (value b y k) := by
  cases k <;> simp [meet,value]

theorem meet_allowed (b : Inputs) (x y : Choice) (hx : Documents.allowed b x)
    (hy : Documents.allowed b y) : Documents.allowed b (meet x y) := by
  obtain ⟨l,u,⟨a,ea⟩,da⟩ := hx
  obtain ⟨m,_,⟨c,ec⟩,dc⟩ := hy
  refine ⟨Nat.le_min.mpr ⟨l,m⟩,Nat.le_trans (Nat.min_le_left ..) u,?_,?_⟩
  · simp only [meet,ea,ec,BookBankGap.result]
    by_cases h : BookBankGap.gross b.bank a ≤ BookBankGap.gross b.bank c
    · exact ⟨a,Prod.ext (by simp; omega) (by simp; omega)⟩
    exact ⟨c,Prod.ext (by simp; omega) (by simp; omega)⟩
  intro n e
  have one := da n e
  have two := dc n e
  simp only [meet]
  omega

end Obligations.Audit.BookFill.Versions
