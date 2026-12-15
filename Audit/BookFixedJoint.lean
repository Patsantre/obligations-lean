import Audit.BookFixedAmount
namespace Obligations.Audit.BookFill.Sales.Timed
open Consistency Composition BookReadings BookChronology Identity Events Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P]
open Origin
variable {a : Archive P} {rows : List (Notice String)}
  (ds : I → Issue a rows sarbash) (f : Policy P)
local notation "S" => applyPolicy (submissions ds) f
local notation "C" => fun i => updated (certified ds f i)
local notation "H" => historiesFrom C
local notation "M" => simultaneous105 C (links C) H (ties S)
namespace Fixed

variable (link : I → I → Prop)

def consistent (es : I → Entry P) :=
  ∀ i j, link i j → (es i).key = (es j).key → compatible (es i) (es j)

def shared :=
  { M with possible := fun u y => (M).possible u y ∧
      ∀ k l : Point H, link k.2 l.2 → (entries ds f k.2).key = (entries ds f l.2).key →
        (entries ds f k.2).terms = (entries ds f l.2).terms ∧
          reply ((C) k.2) (y k) resaleRoot = reply ((C) l.2) (y l) resaleRoot }

theorem shared105 : JointlyRealizable (shared ds f link) ↔ consistent link (entries ds f) := by
  constructor
  · intro test
    let u : Assessment (Point H → Lawsuits String P) Profile :=
      ⟨localHistory H,⟨0,0⟩,⟨0,0⟩,sarbash⟩
    obtain ⟨y,⟨base,hit⟩,sat⟩ := test u ⟨rfl,rfl⟩
    let loc : I → Point H := fun i => (⟨_,Events.empty C⟩,i)
    intro i j edge key
    obtain ⟨terms,eq⟩ := hit (loc i) (loc j) edge key
    have answer := document_reply ds f u y ⟨base,sat⟩
    exact (pair_exact ds f i j key).mp ⟨terms,encoded_inj _ _
      ((answer (loc i)).symm.trans (eq.trans (answer (loc j))))⟩
  intro pass u ok
  have real : JointlyRealizable M := certified105 ds f
  obtain ⟨y,w⟩ := real u ok
  refine ⟨y,⟨w.1,?_⟩,w.2⟩
  intro k l edge key
  obtain ⟨terms,eq⟩ := (pair_exact ds f _ _ key).mpr (pass _ _ edge key)
  have answer := document_reply ds f u y w
  exact ⟨terms,(answer k).trans ((congrArg encoded eq).trans (answer l).symm)⟩

end Fixed
end Obligations.Audit.BookFill.Sales.Timed
