import Audit.BookCoherenceFrozen
namespace Obligations.Audit.BookFill.Documents
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Party : Type}
variable [DecidableEq Party]
  (p : ConsecutivePayments String Party) (q : BookSanctions.Case String Party)
  (terms : Terms) (xs : Lawsuits String Party)
variable (b other : Nat) (c : BookPayments.Contract) (a : Nat)
  (out : PostedPayments String Party) (cut : Moment) (day amount : Nat)

variable (onDay : Nat) (d : Surety.Distribution) {X : Type} {V : X → Type}
  (rows : Supply String Party V missing)
local notation "B" => receive out onDay d
local notation "D" => rest terms rows
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p B a b other cut day amount D


variable {T : Type} (mark : Assessment (Lawsuits String Party) Unit → (BookSuretyPayment.Key ⊕ X) → T)

def docketKey (b : Assessment (Lawsuits String Party) Unit) :
    (BookSuretyPayment.Key ⊕ X) → Option SuretyConsistency.FilingBounds
  | .inl .surviving => some (docket B cut day amount b.history).history
  | _ => none

def linkedFiles (xs ys : Lawsuits String Party) :=
  mark (stamp cut day xs) (.inl .surviving) = mark (stamp cut day ys) (.inl .surviving) ∨
    docket B cut day amount xs = docket B cut day amount ys

def ranges :=
  overlaps (linkedFiles out cut day amount onDay d mark)
    (fun xs => lo amount (summaryOf B cut day xs)) (fun xs => hi amount (summaryOf B cut day xs))

theorem raw_exact (run : p.post = .ok out) (before : due p p.opening = .ok a)
    (after : due p (first p) = .ok b) (ord : b ≤ a)
    (now : (B).file.collectiblePrincipal day p.demand none p.imputation = .ok amount)
    (fixed : staticRows rows)
    :
    BookCoherence.uniform R (BookColumns.plan R W) mark q.reading (histories cut day) ↔
      works R (BookColumns.plan R W) (histories cut day) q.reading ∧
        ranges out cut day amount onDay d mark := by
  constructor
  · intro h
    have good := BookCoherence.pointwise _ _ _ _ _ h
    let file := make p q terms b other a out cut day amount onDay d rows run before after ord now fixed good
    exact ⟨good,(Identity.archive_exact105 file mark).mp h⟩
  rintro ⟨good,compatible⟩
  let file := make p q terms b other a out cut day amount onDay d rows run before after ord now fixed good
  exact (Identity.archive_exact105 file mark).mpr compatible

theorem raw_by_docket (run : p.post = .ok out) (before : due p p.opening = .ok a)
    (after : due p (first p) = .ok b) (ord : b ≤ a)
    (now : (B).file.collectiblePrincipal day p.demand none p.imputation = .ok amount)
    (fixed : staticRows rows)
    :
    BookCoherence.uniform R (BookColumns.plan R W) (docketKey out cut day amount onDay d)
      q.reading (histories cut day) ↔ works R (BookColumns.plan R W) (histories cut day) q.reading := by
  rw [raw_exact p q terms b other a out cut day amount onDay d rows _ run before after ord now fixed]
  apply and_iff_left
  apply (intervals_exact ..).mp
  refine ⟨fun xs => lo amount (summaryOf B cut day xs),?_,?_⟩
  · intro xs
    exact (BookChronology.range ..).mp (endpoints cut day amount _ (summary_ok B cut day xs).2).1
  intro xs ys link
  have same : (docket B cut day amount xs).history = (docket B cut day amount ys).history := by
    rcases link with e|e
    · exact Option.some.inj e
    exact congrArg Assessment.history e
  exact congrArg (fun a : SuretyConsistency.FilingBounds => min a.collectible a.lower) same

end Obligations.Audit.BookFill.Documents
