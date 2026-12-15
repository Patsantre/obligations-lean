import Audit.BookFillBankConflict
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open BookChronology hiding Field
open BookSuretyPayment
open BookBankGap (Field)
variable {Id Party X : Type} {V : X → Type}
variable (terms : Terms) (xs : Lawsuits Id Party) (r : Profile)
open Surety (Moment)
variable {K : Type} [DecidableEq K]

structure Block (K : Type) where
  root : K → Paragraph
  distinct : ∀ i j, root i = root j → i = j
  need : ∀ i, afterBank (root i)
  primary : ∀ i, root i ∈ roots
  unrestricted : ∀ i, LocalVariants.restricted (root i) = false
  args : (i : K) → (entry (root i)).schema.Parameters

variable (b : Block K)
abbrev Block.cell (i : K) := instanceAt (b.root i) (b.args i)
abbrev Block.answer (i : K) := (b.cell i).Outcome
abbrev Block.values := (i : K) → b.answer i
abbrev Block.remaining := outside afterBank b.root

structure Block.Source where
  cut : K → Moment
  known : K → Moment
  facts : (i : K) → (b.cell i).History

variable (d : b.Source)
def Block.request (i : K) : Assessment (b.cell i).History (b.cell i).Reading :=
  ⟨d.facts i,d.cut i,d.known i,select (b.root i) (b.args i) r terms⟩

def Block.valid := ∀ i, (b.cell i).model.admissible (b.request terms r d i)
def Block.solved (y : b.values) := ∀ i, Witness (b.cell i).model (b.request terms r d i) (y i)

def Block.extend (V : X → Type) : K ⊕ X → Type
  | .inl k => b.answer k
  | .inr i => V i

abbrev Block.fields (Id Party : Type) (V : X → Type) := bankFields Id Party (b.extend V)
def Block.line (V : X → Type) (i : K) (v : b.answer i) :
    Sheet (b.fields Id Party V)
  | .inr (some (.inr (some (some (some (some (.inr (.inr (.inr (.inl k)))))))))) =>
    if h : i = k then some (h ▸ v) else none
  | _ => none

def Block.item (V : X → Type) (i : K) : Item Id Party (b.fields Id Party V) (b.root i) :=
  ⟨d.cut i,d.known i,b.args i,fun _ => d.facts i,b.line V i⟩

def blockColumn (i : K) : Columns (Field ⊕ (K ⊕ X)) := freeColumn (.inr (.inl i))
variable (o : Full (b.fields Id Party V))
def Block.read (i : K) : b.answer i := o (blockColumn i)

theorem Block.line_iff (i : K) (v : b.answer i) :
    ParagraphFields.extendsReport o (b.line V i v) ↔ b.read o i = v := by
  constructor
  · intro h
    exact h (blockColumn i) _ (by simp [line,blockColumn,freeColumn])
  rintro h (j | (_ | (l | (_ | (_ | (_ | (_ | (a | (c | (f | (k | z))))))))))) w e
  all_goals simp [line] at e
  by_cases eq : i = k
  · subst k
    simp at e
    exact h.trans e
  simp [eq] at e

end Obligations.Audit.BookFill
