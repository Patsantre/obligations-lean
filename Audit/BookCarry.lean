import Audit.BookTimedTests
namespace Obligations.Audit.BookFill.Sales.Timed
open Consistency Composition BookReadings BookChronology Identity Events Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P]
open Paragraphs ParagraphSources RegistryIdentity BookSuretyPayment ParagraphFields
set_option maxHeartbeats 2000000

variable {X : Type} {V : X → Type} (p : ConsecutivePayments Id P)
  (o z : PostedPayments Id P) (a b other : Nat) (cut : Moment) (day amount n : Nat)
  (t : Terms) (rows : Supply Id P V missing)
local notation "D" => rest t rows
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p o a b other cut day amount D
local notation "Z" => whole p z a b other cut day n D
local notation "U" => index R (paragraph Tag.suit,())

theorem same_row (k : Slot R) (off : k ≠ U) : (W).source k = (Z).source k := by
  obtain ⟨_,⟨j,⟨⟩⟩,eq⟩ := k
  subst_vars
  change index R (j,()) ≠ U at off
  change (installed p o a b other cut day amount t rows j).src =
    (installed p z a b other cut day n t rows j).src
  cases eq : selectTag j with
  | none => rw [lookup p o a b other cut day amount t rows j eq,lookup p z a b other cut day n t rows j eq]
  | some tag =>
    rw [← selected j tag eq] at off ⊢
    cases tag <;> first | rfl | exact False.elim (off rfl)

variable {H K : Type} {T : K → Type} {q : Paragraph}
  (s : BookColumns.Source H K T q) (h : H) (u v : Moment) (r : Profile)

def localQuestion : Question :=
  ⟨q,s.args,⟨s.facts h,u,v,BookReadings.select q s.args r t⟩⟩

def presents (sheet : Outcome K T) (msg : Identity.Reply) :=
  ∃ x, Witness (instanceAt q s.args).model
      ⟨s.facts h,u,v,BookReadings.select q s.args r t⟩ x ∧
    extendsReport sheet (s.report x) ∧ (⟨q,s.args,some x⟩ : Identity.Reply) = msg

end Obligations.Audit.BookFill.Sales.Timed
