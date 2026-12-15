import Audit.BookTraceReplay
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace OriginTrace
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192


open Identity SuretyConsistency
variable {r : Profile}
abbrev Request := Assessment FilingBounds Unit
abbrev Selection := Request → Nat

def minimum (u : Request) := min u.history.collectible u.history.lower
def maximum (u : Request) := min u.history.collectible (u.history.upper + u.history.concurrent)
def award (choose : Selection) (u : Request) := min (maximum u) (max (minimum u) (choose u))

theorem award_ok (choose : Selection) (u : Request) (ok : filingModel.admissible u) :
    Witness filingModel u (award choose u) := by
  let t : State := ⟨u.history.concurrent,u.history.lower,u.history.upper⟩
  have fit : minimum u ≤ award choose u ∧ award choose u ≤ maximum u := by
    change u.history.lower ≤ u.history.upper at ok
    unfold award minimum maximum
    omega
  have h := (BookChronology.range u.cut u.knownThrough.day u.history.collectible t (award choose u)).mpr fit
  exact ⟨h.1,fun i j g => h.2 i j g⟩

def issue (u : Request) : Question := ⟨paragraph .suit,PUnit.unit,u⟩
def decisionOf (n : Nat) : Reply := ⟨paragraph .suit,PUnit.unit,some n⟩

def unpackSuit (q : Question) (e : q.q = paragraph .suit) : Request := by
  obtain ⟨q,a,u⟩ := q
  change q = _ at e
  subst q
  cases a
  exact u

noncomputable section
local instance : DecidableEq Paragraph := Classical.typeDecidableEq _

noncomputable def changeLaw (choose : Selection) (f : Question → Reply) (q : Question) :=
  if h : q.q = paragraph .suit then decisionOf (award choose (unpackSuit q h)) else f q

theorem changed_sound (choose : Selection) {f : Question → Reply} (h : sound f) :
    sound (changeLaw choose f) := by
  rintro ⟨q,a,u⟩ ok
  by_cases e : q = paragraph .suit
  · subst q
    cases a
    unfold changeLaw
    rw [dif_pos rfl]
    exact ⟨_,award_ok choose u ok,rfl⟩
  rw [changeLaw,dif_neg e]
  exact h _ ok

variable (d : Identity.Case Id Party r) (xs : Lawsuits Id Party)

def requestAt := docket d.out d.cut d.day d.amount xs

theorem off_issue (q : Paragraph) (ne : q ≠ paragraph .suit) :
    (query d xs q).q ≠ paragraph .suit := by
  intro eq
  have e : leader q = paragraph .suit := eq
  exact ne (selected q .suit ((no_extra_alias q).symm.trans (congrArg selectTag e))).symm

theorem on_issue (choose : Selection) (f : Question → Reply) :
    changeLaw choose f (query d xs (paragraph .suit)) =
    decisionOf (award choose (requestAt d xs)) := by
  unfold changeLaw
  rw [dif_pos (show (query d xs (paragraph .suit)).q = paragraph .suit from rfl)]
  rfl

end
end OriginTrace
end Obligations.Audit.BookFill.Intake
