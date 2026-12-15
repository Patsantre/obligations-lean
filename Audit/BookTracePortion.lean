import Audit.BookTraceDetailed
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


open Surety.Deadline
structure Mark where
  time : Moment
  route : Surety.FilingRoute
  part : Band
  deriving DecidableEq

structure Marking where
  tranche : Nat
  window : Window
  rows : List Mark

def parts (m : Marking) : Band → Prop := fun b => b ∈ m.rows.map Mark.part

def samePartsList (a b : List Band) :=
  a.all (fun x => decide (x ∈ b)) && b.all (fun x => decide (x ∈ a))

theorem samePartsList_exact (a b : Marking) :
    samePartsList (a.rows.map Mark.part) (b.rows.map Mark.part) = true ↔ parts a = parts b := by
  simp only [samePartsList,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    exact funext fun x => propext ⟨h.1 x,h.2 x⟩
  intro e
  exact ⟨fun x => (congrFun e x).mp,fun x => (congrFun e x).mpr⟩

variable (f : Desk.Form Party Bank) (m : Marking)

def shortForm (x : Mark) : Surety.Filing String Party :=
  let a := f.p.opening
  ⟨a.loan.id,a.terms.id,a.terms.creditor,a.terms.surety,x.time,x.route,x.part.past - x.part.first⟩

def submission (x : Mark) : Submission String Party :=
  let a := f.p.opening
  ⟨a.loan.id,a.terms.id,a.terms.creditor,a.terms.surety,m.tranche,.principal,
    x.part,x.time.day,.ordinary x.route,some x.time.withinDay⟩

def brief := m.rows.map (shortForm f)

def evaluateMarks (collectible : Nat) :=
  protection f.p.opening.terms f.p.opening.loan.id m.tranche .principal
    (Band.all collectible) m.window f.day (m.rows.map (submission f m)) (some f.cut)

def marksWellFormed := ∀ x ∈ m.rows, x.part.first ≤ x.part.past

def assessed (u : Request) := evaluateMarks f m u.history.collectible

theorem lengths_match (x : Mark) :
    (shortForm f x).principalClaimed =
      (submission f m x).portion.past - (submission f m x).portion.first := rfl

end OriginTrace
end Obligations.Audit.BookFill.Intake
