import Obligations.Impossibility
import Obligations.PublicAct
import Obligations.Consistency

namespace Obligations.Audit.AlternativePerformanceConsistency
open Discharge Consistency
open Surety (Moment)
open Subsidiary (Portion)

structure History (P : Type) where
  book : Book String P
  event : Impossibility.Loss P
  ban : PublicAct.Ban P

private def supported [DecidableEq P] (h : History P) (cut seen : Moment) : Prop :=
  let e := h.event
  let a := h.ban
  seen.before cut = false ∧ cut.before e.when = false ∧ e.occurred.atTime seen = some true ∧
  a.target = e.target ∧ a.extent = e.extent ∧ a.starts = e.when ∧ a.starts.before a.issued = false ∧
  a.legalAlternative = e.means.throughOthers ∧ a.legalAlternative.atTime seen = some true ∧
  ∃ d hist p parts, h.book.findDuty e.target = .ok d ∧ d.range e.extent = .ok p ∧
    d.case.schedule.opens.before e.when = true ∧ h.book.history e.target e.when seen = .ok hist ∧
    hist.openParts p e.when seen (includeRestorable := true) = .ok parts ∧
    hist.openParts p e.when seen .beforeEvent (includeRestorable := true) = .ok parts ∧ parts.isEmpty = false

inductive Finding (P : Type) where
  | factual (v : Except (Damages.Issue String) (Impossibility.Result P))
  | legal (v : Except (Damages.Issue String) PublicAct.Assessment)

def model (P : Type) [DecidableEq P] : Model (History P) Unit Unit Unit (Finding P)
    (Impossibility.Result P × PublicAct.Assessment) where
  admissible a := supported a.history a.cut a.knownThrough
  possible a o := o.1 = ⟨a.history.event,a.cut,a.knownThrough,a.history.book.throughDate a.cut,
    .stillPossible,[],false,false⟩ ∧ o.2 = ⟨.unaffected,none,none⟩
  derives a _ _ f := match f with
    | .factual v => v = a.history.event.apply a.history.book a.cut a.knownThrough
    | .legal v => v = a.history.ban.assess a.history.book a.cut a.knownThrough
  satisfies o _ f := match f with
    | .factual v => v = .ok o.1
    | .legal v => v = .ok o.2
  gap _ _ := False

theorem alternative_realizable [DecidableEq P] : JointlyRealizable (model P) := by
  intro a ok
  obtain ⟨clock,started,occurred,_,_,_,order,same,route,d,hist,p,parts,duty,extent,opened,read,
    now,prior,live⟩ := ok
  have legal := PublicAct.legal_alternative a.history.ban a.history.book a.cut a.knownThrough clock order route
  rw [same] at route
  have possible := Impossibility.availableAlternative _ _ route
  have factual := Impossibility.open_part_possible a.history.event a.history.book a.cut a.knownThrough
    d hist p parts clock started occurred duty extent opened read now prior live possible
  refine ⟨(_,_),⟨rfl,rfl⟩,?_⟩
  intro _ _ f law
  cases f with
  | factual _ => exact law.trans factual
  | legal _ => exact law.trans legal

end Obligations.Audit.AlternativePerformanceConsistency
