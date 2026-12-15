import Audit.BookCarryAnswers
namespace Obligations.Audit.BookFill.Sales.Timed
open Consistency Composition BookReadings BookChronology Identity Events Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P]
open Paragraphs ParagraphSources RegistryIdentity BookSuretyPayment ParagraphFields
set_option maxHeartbeats 2000000

variable {r : Profile} (d : Identity.Case Id P r)
variable (e : Revision d)
local notation "D" => rest d.terms d.rows
local notation "R" => refsAt (location d.p d.cut d.day D)
local notation "W" => whole d.p d.out d.a d.b d.other d.cut d.day d.amount D
local notation "Z" => whole d.p e.out d.a d.b d.other d.cut d.day e.amount D
local notation "F" => BookColumns.book R W
local notation "G" => BookColumns.book R Z
local notation "A" => assess (stamp d.cut d.day ([] : Lawsuits Id P)) r
local notation "U" => index R (paragraph Tag.suit,())
local notation "N" => lo e.amount (summaryOf e.out d.cut d.day [])
local notation "E" => revise d e

theorem retain (x : Picks) (mem : x ∈ menu d) : x ∈ menu E := by
  obtain ⟨y,h,eq⟩ := (menu_exact ..).mp mem
  obtain ⟨z,ok,same⟩ := keep_answers d e y h
  apply (menu_exact ..).mpr
  exact ⟨z,ok,fun k => ((triple_eq ..).mp (same _ (distinct_suit k))).trans (eq k)⟩

theorem menu_equiv (x : Picks) : x ∈ menu E ↔ x ∈ menu d :=
  ⟨retain E (reverseChange d e) x,retain d e x⟩

variable (ds : I → Identity.Case Id P r) (changes : ∀ i, Revision (ds i))
  (tie : I → I → Topic → Prop)

def revised (i : I) := revise (ds i) (changes i)

theorem picks_equiv (x : I → Picks) :
    compatiblePicks (revised ds changes) tie x ↔ compatiblePicks ds tie x := by
  have link (i j k) : linkedTopic (revised ds changes) tie i j k ↔ linkedTopic ds tie i j k := by
    unfold linkedTopic revised
    rw [← same_query _ _ _ (distinct_suit k),← same_query (ds j) _ _ (distinct_suit k)]
  unfold compatiblePicks
  simp only [link]
  exact and_congr (forall_congr' fun i => menu_equiv (ds i) (changes i) (x i)) Iff.rfl

theorem baseline_equiv : baseline (revised ds changes) tie ↔ baseline ds tie := by
  rw [picks_iff,picks_iff]
  exact exists_congr (picks_equiv ds changes tie)

end Obligations.Audit.BookFill.Sales.Timed
