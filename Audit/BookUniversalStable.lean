import Audit.BookUniversalTrial
namespace Obligations.Audit.BookFill.Universal
open Consistency Composition BookReadings BookChronology Identity Events Origin Documents
open Paragraphs BookSuretyPayment Sales.Timed
variable {P I : Type} [DecidableEq P] {r : Profile}
variable {a : Archive P} (f : Policy P)

variable {rows : List (Sales.Notice String)} (s : Issue a rows sarbash)
local notation "D" => before f s.trial
local notation "E" => after f s

theorem same_input (xs ys : Lawsuits String P) (q : Paragraph) (off : q ≠ paragraph .suit) :
    query (book D) xs q = query (book E) ys q := by
  rw [query_stable _ _ _ off,query_stable _ ys _ off]
  exact same_query (resolved f s.trial).book (after f s).revision q off

theorem stable_reply (xs ys : Lawsuits String P) (q : Paragraph) (off : q ≠ paragraph .suit) :
    reply (book D) (answerFor D xs) q = reply (book E) (answerFor E ys) q := by
  apply response D xs E ys q _ (same_input f s xs ys q off) (fun _ => rfl)
  intro k _
  cases k <;> rfl

open ParagraphSources RegistryIdentity
def hasGap (b : Question) :=
  ∃ c, (instanceAt b.q b.args).model.gap b.facts c

theorem stable_gap (xs ys : Lawsuits String P) (q : Paragraph) (off : q ≠ paragraph .suit) :
    hasGap (query (book D) xs q) ↔ hasGap (query (book E) ys q) := by
  rw [same_input f s xs ys q off]

variable (ds : I → File a r)
local notation "C" => collection ds
local notation "H" => historiesFrom C
local notation "M" => simultaneous105 C (links C) H (ties (sources ds))

theorem gap_at (u : Assessment (Point H → Lawsuits String P) Profile)
    (k : Point H) (q : Paragraph) :
    (∃ c, (M).gap u ⟨k,⟨(q,()),c⟩⟩) ↔
      hasGap (query ((C) k.2) (u.history k) q) := by
  let d := (C) k.2
  have on := active d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms d.rows q
    (stamp d.cut d.day (u.history k))
  exact ⟨fun ⟨c,h⟩ => ⟨c,h.2⟩,fun ⟨c,h⟩ => ⟨c,on,h⟩⟩

end Obligations.Audit.BookFill.Universal
