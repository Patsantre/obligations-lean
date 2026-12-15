import Audit.BookSparseEntry
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}

variable (rows : I → Entry K V) (keep : Question → Prop) (base : Question → Reply)
local notation "Q" => fun i => Entry.ask (rows i)

def Cell : K ⊕ I → Type
  | .inl k => V k
  | .inr i => Option (Value ((Q) i))

abbrev Sheet := ParagraphFields.Outcome (K ⊕ I) (Cell rows)

noncomputable def recordAt (i : I) (x : Value ((Q) i)) : ParagraphFields.Report (K ⊕ I) (Cell rows) := by
  letI := Classical.propDecidable
  exact fun
    | .inl k => (rows i).write x k
    | .inr j => if (Q) i = (Q) j then some (decode ((Q) j) (put ((Q) i) x)) else none

def ledger (o : Sheet rows) : ParagraphFields.Outcome K V := fun k => o (.inl k)

theorem split (i : I) (x : Value ((Q) i)) (o : Sheet rows) :
    extendsReport o (recordAt rows i x) ↔
      extendsReport (ledger rows o) ((rows i).write x) ∧
      ∀ j, (Q) i = (Q) j → o (.inr j) = decode ((Q) j) (put ((Q) i) x) := by
  constructor
  · intro h
    exact ⟨fun k v e => h (.inl k) v e,fun j eq => h (.inr j) _ (by simp [recordAt,eq])⟩
  rintro ⟨a,b⟩ (k|j) v e
  · exact a k v e
  by_cases eq : (Q) i = (Q) j
  · simp only [recordAt,if_pos eq,Option.some.injEq] at e
    exact (b j eq).trans e
  simp [recordAt,eq] at e

def pinned (b : Question) := keep b ∨ LocalVariants.fixed b.q = true
def holds (i : I) (o : Sheet rows) :=
  ∃ x, Legal ((Q) i) x ∧ (pinned keep ((Q) i) → base ((Q) i) = put ((Q) i) x) ∧
    extendsReport o (recordAt rows i x)

theorem decode_unique {b c : Question} (eq : b = c) (x : Value b) (y : Value c)
    (e : decode c (put b x) = decode c (put c y)) : put b x = put c y := by
  subst c
  rw [read_back,read_back] at e
  rw [Option.some.inj e]

end Obligations.Audit.BookFill.Sparse
