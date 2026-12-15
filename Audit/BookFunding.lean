import Audit.BookFullScope
import Audit.ActFundingReading

namespace Obligations.Audit.BookReadings
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity
variable {I T A K P : Type} [DecidableEq I] [DecidableEq K] [DecidableEq P]
open ActFunding ActPaymentModel ActPayments
variable (resolve : A → I) (ws : List (Wire K P A))
  (b : Assessment (Files K P I T) Profile)

def minimumRule (r : Profile) : Penalty.MinimumUnitReading :=
  if r.keepMinimum then .keepMinimum else .bookGap

def review : Review K P I T := ⟨b.history,b.cut,b.knownThrough,minimumRule b.reading⟩

def fundedModel (T : Type) : Model (Files K P I T) Profile
    (Rule (T := T)) (I × T) (Answers K I T → Prop) (Answers K I T) where
  admissible a := (ActFunding.uniform resolve ws T).admissible (review a)
  possible a := (ActFunding.uniform resolve ws T).possible (review a)
  derives a := (ActFunding.uniform resolve ws T).derives (review a)
  satisfies := (ActFunding.uniform resolve ws T).satisfies
  gap a := (ActFunding.uniform resolve ws T).gap (review a)

theorem funded_joint : JointlyRealizable (fundedModel resolve ws T) :=
  fun a h => uniform_joint _ _ (review a) h

abbrev court := instanceAt ⟨.security,4⟩ PUnit.unit
abbrev distribution := instanceAt ⟨.performance,14⟩ PUnit.unit
abbrev discharge := instanceAt ⟨.termination,1⟩ PUnit.unit

theorem court_reading (r : Profile) (t : Terms) :
    select ⟨.security,4⟩ PUnit.unit r t = minimumRule r := by
  rfl

variable (i : I) (t : T) (out : Answers K I T)
  (w : Witness (fundedModel resolve ws T) b out)

def courtInput (u : Terms) : Assessment court.History court.Reading :=
  let d := b.history.dates i t
  ⟨(b.history.src i).hearing.assessment.history,d.cut,d.known,
    select ⟨.security,4⟩ PUnit.unit b.reading u⟩

theorem court_witness (u : Terms) :
    Witness court.model (courtInput b i t u) (result (applyReading (review b)) i t out).choice := by
  let a := applyReading (review b)
  have act : ArchiveCalendar.AtDate (file a i t) (dates a i t) (result a i t out) :=
    w.2 .award (i,t) _ rfl
  unfold courtInput
  rw [court_reading]
  exact (act.2 _ (.head _)).2.1

theorem court_gap (u : Terms) :
    (fundedModel resolve ws T).gap b (i,t) ↔ court.model.gap (courtInput b i t u) () := by
  change (ActFunding.uniform resolve ws T).gap (review b) (i,t) ↔ _
  rw [ActFunding.gap_iff]
  unfold courtInput
  rw [court_reading]
  exact ⟨fun ⟨r,h⟩ => ⟨h.1,h.2,r⟩,fun ⟨x,y,z⟩ => ⟨z,x,y⟩⟩

end Obligations.Audit.BookReadings
