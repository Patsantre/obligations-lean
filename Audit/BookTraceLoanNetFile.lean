import Audit.BookTraceLoanNet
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


namespace Capital
open Surety.Deadline Surety.Lifecycle

namespace Net
variable (f : Desk.Form Party Bank) (c : Contract) (r : Timing.Reading)

/-- Взыскиваемая сумма по общему графику уже учитывает распределение платежей.
Для нового распределения заново берём остаток договорного лимита. -/
def ceiling (x : Replay.Record Party) :=
  let journal := x.loan.ledger.map Posting.receipt
  (x.loan.terms.remainingLimit x.date journal).getD (match x.loan.endEvent with
    | .debtorLiquidated m => total x.loan x.date m x.loan.tranches false
    | _ => 0)

def make (x : Replay.Record Party) : Option Request :=
  match x.loan.endEvent with
  | .debtorLiquidated m =>
    if m.day ≤ x.date then some (request x.loan x.date m x.loan.tranches (ceiling x))
    else none
  | _ => none

def ask : Option Request := do
  let x ← Replay.capture c f
  let _ ← extractRequest f []
  make x

theorem make_valid (x : Replay.Record Party) (q : Request) (h : make x = some q) :
    SuretyConsistency.filingModel.admissible q := by
  unfold make at h
  split at h
  · split at h
    · rename_i _active
      cases Option.some.inj h
      exact valid _ _ _ _ _
    contradiction
  contradiction

theorem ask_valid (q : Request) (h : ask f c = some q) :
    SuretyConsistency.filingModel.admissible q := by
  unfold ask at h
  cases a : Replay.capture c f with
  | none => simp [a,bind,Option.bind] at h
  | some x =>
    cases b : extractRequest f [] with
    | none => simp [a,b,bind,Option.bind] at h
    | some orig =>
      simp only [a,b,bind,Option.bind] at h
      exact make_valid x q h

abbrev Row := Allocated.Row

def read : Option Row :=
  if Timing.supported f c then
    match extract f (Timing.project r c), ask f (Timing.project r c) with
    | .ok o,some q => some ⟨q,o.result⟩
    | _,_ => none
  else none

def sourced (x : Row) :=
  Timing.supported f c = true ∧
  (∃ o, extract f (Timing.project r c) = .ok o ∧ o.result = x.result) ∧
  ask f (Timing.project r c) = some x.query

theorem read_exact (x : Row) : read f c r = some x ↔ sourced f c r x := by
  cases x
  cases h : Timing.supported f c <;> cases a : extract f (Timing.project r c) <;>
    cases b : ask f (Timing.project r c) <;>
    simp [read,sourced,h,a,b] <;> exact and_comm


def faithful (x : Row) :=
  minimum x.query = x.result.confirmed ∧
  maximum x.query = x.result.confirmed + x.result.undecided

def checkRow : Option Row → Bool
  | none => false
  | some x => decide (minimum x.query = x.result.confirmed ∧
    maximum x.query = x.result.confirmed + x.result.undecided)

theorem checkRow_exact :
    checkRow (read f c r) = true ↔ ∃ x, sourced f c r x ∧ faithful x := by
  simp only [← read_exact]
  cases _h : read f c r <;> simp [checkRow,faithful]

theorem same_question (x y : Row) (a : faithful x) (b : faithful y) (e : x.query = y.query) :
    x.result = y.result := by
  rcases x with ⟨q,⟨v,w⟩⟩
  rcases y with ⟨s,⟨i,j⟩⟩
  change q = s at e
  subst s
  simp only [faithful] at a b
  simp only [Protected.mk.injEq]
  omega

end Net

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
