import Audit.BookFillResidualPairs
import Audit.BookBankGapTests
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open BookChronology hiding Field
open BookSuretyPayment
open BookBankGap (Field)
variable {Id Party X : Type} {V : X → Type}
variable (terms : Terms) (xs : Lawsuits Id Party) (r : Profile)
variable (bank : BookBankGap.Case) (gap : Option Int)

def bankType (V : X → Type) : Field ⊕ X → Type
  | .inl _ => Int
  | .inr i => V i

abbrev bankFields (Id Party : Type) (V : X → Type) := titleFields Id Party (bankType V)

def bankRoot : Bool → Paragraph
  | false => bank20
  | true => bank22

abbrev afterBank := outside afterTitle bankRoot

theorem bankDistinct (i j : Bool) (eq : bankRoot i = bankRoot j) : i = j := by
  cases i <;> cases j <;> first | rfl | cases eq

theorem bankNeed (i : Bool) : afterTitle (bankRoot i) := by
  cases i
  · exact need20
  exact need22

theorem bankPrimary (i : Bool) : bankRoot i ∈ roots := by
  cases i
  · exact root20
  exact root22

def bankLine (V : X → Type) (f : Field → Option Int) : ResidualSheet Id Party (bankType V)
  | .inr (some (.inr (some (some (some (some (.inr (.inr (.inl k))))))))) => f k
  | _ => none

def bankItem (V : X → Type) : (i : Bool) → Item Id Party (bankFields Id Party V) (bankRoot i)
  | false => ⟨bank.cut,bank.known,PUnit.unit,fun _ => bank.loss,fun s => bankLine V (BookBankGap.allocation s)⟩
  | true => ⟨bank.cut,bank.known,PUnit.unit,fun _ => bank.charge,fun v => bankLine V (BookBankGap.liability gap v)⟩

variable (o : Full (bankFields Id Party V))

def bankAt (k : Field) : Int := o (freeColumn (.inl k))

theorem bank_line (f : Field → Option Int) :
    ParagraphFields.extendsReport o (bankLine V f) ↔ ParagraphFields.extendsReport (bankAt o) f := by
  constructor
  · exact fun h k => h (freeColumn (.inl k))
  rintro h (i | (_ | (l | (_ | (_ | (_ | (_ | (j | (k | (f | z)))))))))) a e
  all_goals first | exact h _ a e | cases e

theorem bank_ready (i : Bool) :
    ready (bankItem (Id := Id) (Party := Party) bank gap V i) terms xs r := by
  cases i
  · refine ⟨bank.admissible,?_⟩
    intro x y _ _ eq; change x = y at eq; rw [eq]
  refine ⟨trivial,?_⟩
  intro x y _ _ eq; change x = y at eq; rw [eq]

end Obligations.Audit.BookFill
