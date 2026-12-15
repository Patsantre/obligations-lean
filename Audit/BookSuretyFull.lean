import Audit.BookSuretyProgram
namespace Obligations.Audit.BookSuretyPayment
open Consistency Composition PaymentAllocation PaymentConsistency PaymentDischargeConsistency
open Surety SuretyConsistency
open Paragraphs RegistryIdentity BookReadings BookChronology
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (out : PostedPayments Id Party)
  (a b other : Nat) (cut : Moment) (day amount : Nat)
variable {X : Type} {V : X → Type}

def selectTag : Paragraph → Option Tag
  | ⟨.performance,⟨14,_⟩⟩ => some .allocate
  | ⟨.termination,⟨1,_⟩⟩ => some .perform
  | ⟨.security,⟨10,_⟩⟩ => some .repeatCash
  | ⟨.security,⟨11,_⟩⟩ => some .suit
  | _ => none

theorem selected (q : Paragraph) (t : Tag) (h : selectTag q = some t) : paragraph t = q := by
  unfold selectTag at h
  split at h <;> cases h <;> rfl

theorem no_extra_alias (q : Paragraph) :
    selectTag (ParagraphSources.leader q) = selectTag q := by
  let code : Option Tag → Nat
    | none => 0
    | some .allocate => 1
    | some .perform => 2
    | some .repeatCash => 3
    | some .suit => 4
  have all : ParagraphReview.paragraphs.all (fun x =>
    code (selectTag (ParagraphSources.leader x)) == code (selectTag x)) = true := rfl
  have h := eq_of_beq (List.all_eq_true.mp all q (ParagraphReview.covers q))
  generalize selectTag (ParagraphSources.leader q) = l at *
  generalize selectTag q = u at *
  rcases l with _|(_|_|_|_) <;> rcases u with _|(_|_|_|_) <;> first | rfl | simp [code] at h

example : (ParagraphReview.paragraphs.filter fun q => (selectTag q).isNone).length = 101 := rfl

def Value (V : X → Type) : Key ⊕ X → Type
  | .inl _ => Option Nat
  | .inr k => V k

def widen {H : Type} (V : X → Type) {q : Paragraph}
    (c : BookColumns.Source H Key (fun _ => Option Nat) q) :
    BookColumns.Source H (Key ⊕ X) (Value V) q where
  args := c.args
  facts := c.facts
  report x
    | .inl k => c.report x k
    | .inr _ => none

structure Rest (Id Party : Type) (V : X → Type) where
  location : Paragraph → Address Unit Unit
  terms : Terms
  active : Paragraph → Assessment (Lawsuits Id Party) Unit → Bool
  source : (q : Paragraph) → selectTag q = none → Moment → Moment →
    BookColumns.Source (Lawsuits Id Party) (Key ⊕ X) (Value V) q

variable (d : Rest Id Party V)

def location (q : Paragraph) (_ : Unit) : Address Unit Unit :=
  match selectTag q with
  | none => d.location q
  | some i => let u := addr p cut day i; ⟨(),(),u.cut,u.known⟩

def rowFor (q : Paragraph) (atTime known : Moment) : BookColumns.Source (Lawsuits Id Party) (Key ⊕ X) (Value V) q :=
  match h : selectTag q with
  | none => d.source q h atTime known
  | some i => selected q i h ▸ widen V (source p out a b other cut day amount i)

def whole : BookColumns.Table (refsAt (location p cut day d)) (Lawsuits Id Party) (Key ⊕ X) (Value V) where
  source k := rowFor p out a b other cut day amount d (number _ k) k.val.2.2.2.1 k.val.2.2.2.2
  terms _ _ := d.terms
  active i u := (selectTag i.1).isSome || d.active i.1 u

end Obligations.Audit.BookSuretyPayment
