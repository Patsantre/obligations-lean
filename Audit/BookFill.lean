import Audit.BookSuretyWholeTests
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}

structure Item (Id Party : Type) (V : X → Type) (q : Paragraph) where
  cut : Moment
  known : Moment
  src : BookColumns.Source (Lawsuits Id Party) (BookSuretyPayment.Key ⊕ X) (Value V) q

abbrev Supply (Id Party : Type) (V : X → Type) (need : Paragraph → Prop) :=
  ∀ q, need q → Item Id Party V q

variable {q : Paragraph} (i : Item Id Party V q) (terms : Terms) (xs : Lawsuits Id Party) (r : Profile)

def input : Assessment (instanceAt q i.src.args).History (instanceAt q i.src.args).Reading :=
  ⟨i.src.facts xs,i.cut,i.known,select q i.src.args r terms⟩

def ready :=
  let m := (instanceAt q i.src.args).model
  let a := input i terms xs r
  m.admissible a ∧ ∀ x y, Witness m a x → Witness m a y →
    LocalVariants.same q m a x y → i.src.report x = i.src.report y

def fits (o : Full V) :=
  ∃ x, Witness (instanceAt q i.src.args).model (input i terms xs r) x ∧
    ParagraphFields.extendsReport o (i.src.report x)

def missing (q : Paragraph) := selectTag q = none

theorem alias (q : Paragraph) (h : missing q) : missing (leader q) :=
  (no_extra_alias q).trans h

variable (s : Supply Id Party V missing)

def rest : Rest Id Party V where
  location q := match h : selectTag q with
  | none =>
    let x := s (leader q) (alias q h)
    ⟨(),(),x.cut,x.known⟩
  | some _ => ⟨(),(),⟨0,0⟩,⟨0,0⟩⟩
  terms := terms
  active _ _ := true
  source n h _ _ := (s n h).src

def allReady {need : Paragraph → Prop} (d : Supply Id Party V need) :=
  ∀ q (h : need q), q ∈ roots → ready (d q h) terms xs r

def allFit {need : Paragraph → Prop} (d : Supply Id Party V need) (o : Full V) :=
  ∀ q (h : need q), q ∈ roots → fits (d q h) terms xs r o

end Obligations.Audit.BookFill
