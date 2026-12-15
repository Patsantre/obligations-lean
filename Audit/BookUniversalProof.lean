import Audit.BookUniversalStable
namespace Obligations.Audit.BookFill.Universal
open Consistency Composition BookReadings BookChronology Identity Events Origin Documents
open Paragraphs BookSuretyPayment Sales.Timed
variable {P I : Type} [DecidableEq P] {r : Profile}
variable {a : Archive P} (f : Policy P)

variable {rows : List (Sales.Notice String)} (ds : I → Issue a rows sarbash)
local notation "B" => fun i => before f (Issue.trial (ds i))
local notation "D" => fun i => after f (ds i)
local notation "C" => collection D
local notation "H" => historiesFrom C
local notation "M" => simultaneous105 C (links C) H (ties (sources D))
local notation "Z" => restrict D H

theorem all_paragraphs (u : Assessment (Point H → Lawsuits String P) Profile)
    (ok : (M).admissible u) :
    Witness M u Z ∧
    ∀ k : Point H, ∀ q : Paragraph,
      Sales.Timed.accepted (query ((C) k.2) (u.history k) q) (reply ((C) k.2) ((Z) k) q) ∧
      ((∃ c, (M).gap u ⟨k,⟨(q,()),c⟩⟩) ↔ hasGap (query ((C) k.2) (u.history k) q)) ∧
      (q ≠ paragraph .suit → ∀ xs : Lawsuits String P,
        reply ((C) k.2) ((Z) k) q = reply (collection B k.2) (answerFor ((B) k.2) xs) q ∧
        ((∃ c, (M).gap u ⟨k,⟨(q,()),c⟩⟩) ↔ hasGap (query (collection B k.2) xs q))) := by
  refine ⟨notice_witness f ds u ok,?_⟩
  intro k q
  have eq : u.history = localHistory H := ok.2
  have gap := gap_at D u k q
  refine ⟨?_,gap,?_⟩
  · rw [eq]
    exact (answer_complete ((D) k.2) (localHistory H k)).2 q
  intro off xs
  exact ⟨(stable_reply f (ds k.2) xs (localHistory H k) q off).symm,
    gap.trans (stable_gap f (ds k.2) xs (u.history k) q off).symm⟩

theorem one_solution :
    ∃ z, (∀ u, (M).admissible u → Witness M u z) ∧
      ∀ k : Point H, reply ((C) k.2) (z k) resaleRoot = encoded (fromDocument ds f k.2) := by
  let u : Assessment (Point H → Lawsuits String P) Profile :=
    ⟨localHistory H,⟨0,0⟩,⟨0,0⟩,sarbash⟩
  exact ⟨Z,notice_witness f ds,document_reply ds f u Z (notice_witness f ds u ⟨rfl,rfl⟩)⟩

end Obligations.Audit.BookFill.Universal
