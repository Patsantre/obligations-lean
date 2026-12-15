import Audit.BookCarryMenu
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

def change (a : Record Id P) : Revision a.source := by
  have eq := unchanged a.data.base (Summary.pool a.source.p a.data) a.data.lots
  refine ⟨Summary.posted a.source.p a.data,a.data.amount,?_,?_,?_,((calculate_exact ..).mp a.read).final⟩
  · rw [a.grouped]; exact eq.1
  · rw [a.grouped]; exact eq.2.1
  rw [a.grouped]
  exact congrArg (·.id) eq.2.2.1

variable (ds : I → Record Id P) (tie : I → I → Topic → Prop)
def originals (i : I) := (ds i).source
local notation "C" => originals ds

theorem revisited (h : Common ds) : joint ds tie ↔ baseline C tie := by
  rw [archive105 ds tie h,← picks_iff]
  exact baseline_equiv C (fun i => change (ds i)) tie

theorem simultaneous (h : Common ds) (ok : consistentFacts C (fun _ => [])) :
    joint ds tie ↔ JointlyRealizable (simultaneous105 C (links C) (historiesFrom C) tie) :=
  (revisited ds tie h).trans ((filings_exact _ tie ok).trans (baseline_iff _ tie ok)).symm

theorem common_journal (j : Journal Id P) (read : ∀ i, recorded j ((C) i))
    (rows : ∀ i k, sameSnapshot ((C) i) ((C) k) → (ds i).rows = (ds k).rows) : Common ds := by
  refine ⟨(facts j C read).1,?_⟩
  intro i k same
  change sameSnapshot ((C) i) ((C) k) at same
  have debt : debtOf ((C) i).p = debtOf ((C) k).p := Prod.ext same.1.1 same.1.2
  have old := (read i).2
  rw [debt,same.2.1,same.2.2,(read k).2] at old
  exact ⟨(Prod.mk.inj (Option.some.inj old).symm).1,rows i k same⟩

open Origin
variable {archive : Archive P} (ts : I → Trial archive sarbash) (f : Policy P)
  (plans : I → Record String P)
local notation "S" => applyPolicy ts f

theorem choices105 (source : originals plans = books S)
    (rows : ∀ i k, sameSnapshot (originals plans i) (originals plans k) →
      (plans i).rows = (plans k).rows) : joint plans (ties S) := by
  have read (i) : recorded archive.journal (originals plans i) := by
    rw [source]
    exact ((ts i).origin _ (selection _ (ts i).valid (f (courtId (ts i).q))).1).payment
  apply (simultaneous _ _ (common_journal plans _ read rows) (facts _ _ read)).mpr
  rw [source]
  exact Events.all_choices ts f

end Obligations.Audit.BookFill.Sales.Timed
