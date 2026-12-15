import Audit.BookOrderCompactPostingProbe
namespace Obligations.Audit.FiniteConsistency
open BookFill BookFill.Sales BookFill.Sales.Timed BookFill.Sales.Timed.OrderAudit
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open FromForm FromForm.Common FromForm.Common.Union.Calendar
open FromForm.Common.Union.Calendar.Court FromForm.Common.Union.Calendar.Court.Recovered

variable {P B J Q : Type} [DecidableEq P] [DecidableEq B]
open Surety (Moment)
open Subsidiary (Portion)
open PortionPartitionConsistency
namespace History
namespace Posting
open Refunds

variable (r : Setoff.Result P)
def survey : List (Probe P) → Except (Damages.Issue String) (List Stamp)
  | [] => .ok []
  | q :: qs => do
    let x ← probe r q
    let xs ← survey qs
    return x :: xs

def confirmed (a : State) (ss : List Stamp) := ∀ s ∈ ss, states s a

theorem survey_exact (a : State) (qs : List (Probe P)) :
    (∃ ss, survey r qs = .ok ss ∧ confirmed a ss) ↔ ∀ q ∈ qs, reflects r a q := by
  induction qs with
  | nil => simp [survey,confirmed]
  | cons q qs ih =>
    have step : (∀ x ∈ q :: qs, reflects r a x) ↔ reflects r a q ∧ ∀ x ∈ qs, reflects r a x := by
      simp
    rw [step,← ih]
    cases h : outstanding r q with
    | error err => simp [reflects,h,survey,probe,bind,Except.bind,Except.map]
    | ok n =>
      cases k : survey r qs with
      | error err => simp [survey,probe,h,k,bind,Except.bind,Except.map]
      | ok ss =>
        simp [survey,probe,h,k,bind,Except.bind,Except.map,pure,Except.pure,confirmed,reflects,
          single r a q n h]

def stampsFor : List (Pair P) → List Stamp
  | [] => []
  | p :: ps => pin p true :: pin p false :: stampsFor ps

def recordedBoth (ps : List (Pair P)) (a : State) := ∀ p ∈ ps, ∀ b, states (pin p b) a

theorem stamps_exact (ps : List (Pair P)) (a : State) :
    confirmed a (stampsFor ps) ↔ recordedBoth ps a := by
  induction ps with
  | nil => simp [stampsFor,confirmed,recordedBoth]
  | cons p ps ih =>
    have step : confirmed a (stampsFor (p :: ps)) ↔
        states (pin p true) a ∧ states (pin p false) a ∧ confirmed a (stampsFor ps) := by
      simp [confirmed,stampsFor]
    rw [step,ih]
    simp only [recordedBoth,List.forall_mem_cons]
    exact ⟨fun ⟨x,y,h⟩ => ⟨fun b => by cases b; exact y; exact x,h⟩,
      fun ⟨h,k⟩ => ⟨h true,h false,k⟩⟩

theorem atPosting (ps : List (Pair P)) (a : State) (ok : recordedBoth ps a)
    (p : Pair P) (m : p ∈ ps) (side : Bool) :
    amount a (key p side) p.item.effective (part p side) = p.item.units := by
  exact (states_amount _ _ (ok p m side)).trans (length_eq p side)

end Posting
end History
end Obligations.Audit.FiniteConsistency
