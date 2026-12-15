import Audit.BookCarrySlot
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

theorem keep_answers (y : (planOf d).Result) (base : runAt d [] y) :
    ∃ z, runAt E [] z ∧ ∀ q, q ≠ paragraph .suit → reply E z q = reply d y q := by
  obtain ⟨pick,eq,valid⟩ := assignments R F (domain (histories d.cut d.day) r) A y base.1
  let o := setSurviving y.1 N
  have sheet := revise_sheet d e y.1 (RegistryIdentity.extract R F _ _ y base.1)
  have each (k : Slot R) : ∃ v : Answer R G k, explains R G A o k v ∧
      (k ≠ U → (⟨number R k,(G).args k,some v⟩ : Identity.Reply) = ⟨_,(F).args k,pick k⟩) := by
    by_cases h : k = U
    · obtain ⟨v,hv⟩ := sheet k (every_slot d.p e.out d.a d.b d.other d.cut d.day e.amount d.terms r d.rows [] k)
      exact ⟨v,hv,fun off => False.elim (off h)⟩
    obtain ⟨x,hit,hx⟩ := valid k (every_slot d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms r d.rows [] k)
    obtain ⟨v,hv,same⟩ := slot_reply d e k h y.1 x hx
    rw [hit]
    exact ⟨v,hv,fun _ => same⟩
  let next := fun k => some (Classical.choose (each k))
  let z : (planOf E).Result := (o,fun i => next (index R i))
  have w : Witness (planOf E).model ((planOf E).view []) z := by
    have result := RegistryIdentity.assemble R G (domain (histories d.cut d.day) r) A o next
      (fun k _ => ⟨_,rfl,(Classical.choose_spec (each k)).1⟩)
    have on (i) : (G).active i A = true := by
      obtain ⟨j,⟨⟩⟩ := i
      exact active d.p e.out d.a d.b d.other d.cut d.day e.amount d.terms d.rows j _
    simp only [on,if_true] at result
    exact result
  have keep (q) (h : q ≠ paragraph .suit) : reply E z q = reply d y q := by
    have on := active d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms d.rows q (stamp d.cut d.day [])
    have hit := (Classical.choose_spec (each (index R (q,())))).2 (off_suit d q h)
    exact hit.trans (congrArg (fun x => (⟨_,(F).args (index R (q,())),x⟩ : Identity.Reply)) (eq (q,()) on).symm)
  refine ⟨z,⟨w,?_⟩,keep⟩
  intro q fixed
  have h : q ≠ paragraph .suit := by
    rintro rfl
    change false = true at fixed
    contradiction
  rw [keep q h,← same_query d e q h]
  exact base.2 q fixed

end Obligations.Audit.BookFill.Sales.Timed
