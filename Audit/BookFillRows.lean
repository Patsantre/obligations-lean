import Audit.BookFill
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (out : PostedPayments Id Party)
  (a b other : Nat) (cut : Moment) (day amount : Nat)
  (terms : Terms) (xs : Lawsuits Id Party) (r : Profile) (s : Supply Id Party V missing)
local notation "D" => rest terms s
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p out a b other cut day amount D

def installed (q : Paragraph) : Item Id Party V (leader q) :=
  let loc := location p cut day D q ()
  ⟨loc.cut,loc.known,(W).source (index R (q,()))⟩

theorem lookup (q : Paragraph) (h : missing q) :
    installed p out a b other cut day amount terms s q = s (leader q) (alias q h) := by
  let loc := location p cut day D q ()
  change Item.mk loc.cut loc.known
    (rowFor p out a b other cut day amount D (leader q) loc.cut loc.known) = _
  have e : loc = ⟨(),(),(s (leader q) (alias q h)).cut,(s (leader q) (alias q h)).known⟩ := by
    dsimp only [loc,location]
    unfold missing at h
    rw [h]
    dsimp only [rest]
    split <;> first | rfl | (rename_i bad; rw [h] at bad; contradiction)
  rw [e]
  have g : selectTag (leader q) = none := alias q h
  unfold rowFor
  split <;> first | rfl | (rename_i bad; rw [g] at bad; contradiction)

theorem active (q : Paragraph) (u : Assessment (Lawsuits Id Party) Unit) :
    (W).active (q,()) u = true := by simp [whole,rest]

theorem valid_row (q : Paragraph) (h : missing q) :
    LocalVariants.validUse (row R (BookColumns.book R W) (q,())) (assess (stamp cut day xs) r) ↔
      ready (s (leader q) (alias q h)) terms xs r := by
  rw [← lookup p out a b other cut day amount terms s q h]
  exact ⟨fun g => g (active p out a b other cut day amount terms s q _),fun g _ => g⟩

theorem fit_row (o : Full V) (q : Paragraph) (h : missing q) :
    BookColumns.accepts R W (stamp cut day xs) r o (q,()) ↔
      fits (s (leader q) (alias q h)) terms xs r o := by
  rw [← lookup p out a b other cut day amount terms s q h]
  exact ⟨fun g => g (active p out a b other cut day amount terms s q _),fun g _ => g⟩

end Obligations.Audit.BookFill
