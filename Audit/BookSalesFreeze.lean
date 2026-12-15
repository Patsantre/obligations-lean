import Audit.BookSalesBuild
namespace Obligations.Audit.BookFill.Sales
open Consistency Composition BookReadings BookChronology Identity
open Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P] {r : Profile}
open Paragraphs ParagraphSources RegistryIdentity BookSuretyPayment
set_option maxHeartbeats 1500000
variable {X : Type} {V : X → Type} (p : ConsecutivePayments Id P)
  (o z : PostedPayments Id P) (a b other : Nat) (cut : Moment) (day amount : Nat)
  (d : Rest Id P V)
local notation "R" => refsAt (location p cut day d)
local notation "W" => whole p o a b other cut day amount d
local notation "Z" => whole p z a b other cut day amount d

def freeze {K : Type} {T : K → Type} {q : Paragraph}
    (c : BookColumns.Source (Lawsuits Id P) K T q) : BookColumns.Source (Lawsuits Id P) K T q := ⟨c.args,fun _ => c.facts [],c.report⟩

def initialTable (t : BookColumns.Table R (Lawsuits Id P) (Key ⊕ X) (Value V)) :=
  {t with source := fun k => freeze (t.source k)}

theorem start_row (same : o.file.journal = z.file.journal) (q : Paragraph) (t u : Moment) :
    freeze (rowFor p o a b other cut day amount d q t u) =
    freeze (rowFor p z a b other cut day amount d q t u) := by
  unfold rowFor
  split
  · rfl
  next i h =>
    have eq := selected q i h
    subst q
    cases i <;> try rfl
    have e : fromSuit o = fromSuit z := by
      funext n k
      cases k <;> first | rfl | simp [fromSuit,same]
    simp only [BookSuretyPayment.source,widen,freeze,e]
    rfl

theorem same_start (same : o.file.journal = z.file.journal) :
    initialTable p cut day d W = initialTable p cut day d Z := by
  have eq : (fun k => freeze ((W).source k)) = fun k => freeze ((Z).source k) :=
    funext fun _ => start_row p o z a b other cut day amount d same _ _ _
  unfold initialTable
  rw [eq]
  rfl

end Obligations.Audit.BookFill.Sales
