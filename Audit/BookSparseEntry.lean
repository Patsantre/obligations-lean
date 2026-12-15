import Audit.BookTraceLoanAtlasExample
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}

abbrev Value (b : Question) := (instanceAt b.q b.args).Outcome
abbrev Valid (b : Question) := (instanceAt b.q b.args).model.admissible b.facts
abbrev Legal (b : Question) (x : Value b) :=
  Witness (instanceAt b.q b.args).model b.facts x

def put (b : Question) (x : Value b) : Reply := ⟨b.q,b.args,some x⟩

theorem put_inj {b : Question} {x y : Value b} (e : put b x = put b y) : x = y := by
  unfold put at e
  injection e with _ h
  injection h with _ v
  exact Option.some.inj v

noncomputable def decode (b : Question) (y : Reply) : Option (Value b) := by
  letI := Classical.propDecidable
  exact if h : ∃ x, put b x = y then some h.choose else none

theorem read_back (b : Question) (x : Value b) : decode b (put b x) = some x := by
  have found : ∃ z, put b z = put b x := ⟨x,rfl⟩
  simp only [decode,dif_pos found,put_inj found.choose_spec]

structure Entry (K : Type) (V : K → Type) where
  ask : Question
  write : Value ask → ParagraphFields.Report K V
  valid : Valid ask
  invariant : ∀ x y, Legal ask x → Legal ask y →
    LocalVariants.same ask.q (instanceAt ask.q ask.args).model ask.facts x y → write x = write y

def agrees (e : Entry K V) (g : Question → Reply) (o : ParagraphFields.Outcome K V) :=
  ∃ x, Legal e.ask x ∧ g e.ask = put e.ask x ∧ extendsReport o (e.write x)

def solves (rows : I → Entry K V) (keep : Question → Prop) (base : Question → Reply)
    (on : I → Prop) :=
  ∃ (g : Question → Reply) (o : ParagraphFields.Outcome K V),
    sound g ∧ (∀ b, keep b → g b = base b) ∧ ∀ i, on i → agrees (rows i) g o

end Obligations.Audit.BookFill.Sparse
