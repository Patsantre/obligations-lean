import Audit.BookFillChargesBoundary
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
  (p : ConsecutivePayments Id Party) (q : BookSanctions.Case Id Party)
  (terms : Terms) (xs : Lawsuits Id Party)

variable (x : Option Nat) (comparison : Nat)

def conclude (pair : Nat × Nat) : BookSanctions.Result :=
  ⟨x,x.map (fun _ => pair),x.map (BookSanctions.settled q)⟩

def compared (pair : Nat × Nat) :=
  Witness (OffsetDamagesConsistency.model Id Party) (BookSanctions.offset q (x.getD comparison)) pair

theorem primary (ok : BookSanctions.valid q) (allowed : BookSanctions.allowed q x)
    {pair} (w : compared q x comparison pair) :
    Witness (BookSanctions.model q) (BookSanctions.atDate q) (conclude q x pair) := by
  apply (BookSanctions.witness_iff ..).mpr
  refine ⟨allowed,?_⟩
  intro i
  cases i with
  | tariff _ _ => exact BookSanctions.tariff_ok q ok
  | court => exact BookSanctions.decision q x allowed
  | offset =>
    cases x with
    | none => rfl
    | some m => exact ⟨pair,rfl,w⟩
  | combined =>
    cases x with
    | none => rfl
    | some m => exact ⟨rfl,BookSanctions.recompute q ok m⟩

theorem independent (ok : BookSanctions.valid q) (allowed : BookSanctions.allowed q x)
    {i j u v} (h : compared q x i u) (g : compared q x j v) :
    conclude q x u = conclude q x v :=
  BookSanctions.unique q (primary q x i ok allowed h) (primary q x j ok allowed g) rfl

def resultKind (V : X → Type) : Option X → Type
  | none => BookSanctions.Result
  | some k => V k

def offsetRoot : Paragraph := ⟨.liability,2⟩
def afterOffset := exceptFor afterCharges offsetRoot
theorem wantOffset : afterCharges offsetRoot := (remaining_exact ..).mp rfl

def offsetLine (V : X → Type) (pair : Nat × Nat) : Report Id Party (resultKind V)
  | .inr (some (.inl true)) => some x
  | .inr (some (.inr (some none))) => some (conclude q x pair)
  | _ => none

def offsetItem (V : X → Type) : Item Id Party (fields Id Party (resultKind V)) offsetRoot :=
  ⟨q.interest.cut,q.interest.knownThrough,⟨Id,Party,inferInstance,inferInstance,PUnit.unit⟩,
    fun _ => (BookSanctions.offset q (x.getD comparison)).history,offsetLine q x V⟩

theorem offset_ready (ok : BookSanctions.valid q) :
    ready (offsetItem q x comparison V) terms xs q.reading := by
  refine ⟨BookSanctions.offset_valid q ok _,?_⟩
  intro u v _ _ eq
  change u = v at eq
  rw [eq]

end Obligations.Audit.BookFill
