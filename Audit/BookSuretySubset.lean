import Audit.BookSuretyFull
namespace Obligations.Audit.BookSuretyPayment
open Consistency Composition PaymentAllocation PaymentConsistency PaymentDischargeConsistency
open Surety SuretyConsistency
open Paragraphs RegistryIdentity BookReadings BookChronology
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (out : PostedPayments Id Party)
  (a b other : Nat) (cut : Moment) (day amount : Nat)
variable {X : Type} {V : X → Type}
variable (d : Rest Id Party V)
local notation "A" => addr p cut day
local notation "T" => table p out a b other cut day amount
local notation "W" => whole p out a b other cut day amount d
local notation "R" => refsAt (location p cut day d)
variable (xs : Lawsuits Id Party) (r : Profile)
open ParagraphFields (extendsReport Outcome)

abbrev Full (V : X → Type) := Outcome (Key ⊕ X) (Value V)

def read (o : Full V) : Ledger := fun k => o (.inl k)

theorem widened {H : Type} {q : Paragraph} (c : BookColumns.Source H Key (fun _ => Option Nat) q)
    (o : Full V) (x : (instanceAt q c.args).Outcome) :
    extendsReport o ((widen V c).report x) ↔ extendsReport (read o) (c.report x) := by
  constructor
  · exact fun h k => h (.inl k)
  rintro h (k|k) v e
  · exact h k v e
  contradiction

theorem included (o : Full V) (i : Tag) :
    BookColumns.accepts R W (stamp cut day xs) r o (paragraph i,()) ↔
      entries p out a b other cut day amount xs r (read o) i := by
  have lift (j : Tag) (x : (instanceAt (paragraph j) (source p out a b other cut day amount j).args).Outcome) :=
    widened (source p out a b other cut day amount j) o x
  cases i <;> constructor <;> intro all _ <;> obtain ⟨x,h,w⟩ := all rfl
  · exact ⟨x,h,(lift .allocate x).mp w⟩
  · exact ⟨x,h,(lift .allocate x).mpr w⟩
  · exact ⟨x,h,(lift .perform x).mp w⟩
  · exact ⟨x,h,(lift .perform x).mpr w⟩
  · exact ⟨x,h,(lift .repeatCash x).mp w⟩
  · exact ⟨x,h,(lift .repeatCash x).mpr w⟩
  · exact ⟨x,h,(lift .suit x).mp w⟩
  · exact ⟨x,h,(lift .suit x).mpr w⟩

theorem valid_included (ord : b ≤ a) (i : Tag) :
    LocalVariants.validUse (row R (BookColumns.book R W) (paragraph i,())) (assess (stamp cut day xs) r) := by
  intro on
  constructor
  · have good := valid p out a b other cut day amount xs r ord
    cases i
    · exact (good .allocate rfl).1
    · exact (good .perform rfl).1
    · exact (good .repeatCash rfl).1
    · exact (good .suit rfl).1
  · intro x y _ _ eq
    cases i <;> change x = y at eq <;> rw [eq]

end Obligations.Audit.BookSuretyPayment
