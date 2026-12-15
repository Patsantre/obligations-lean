import Audit.BookTraceLoanDueScan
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

namespace Due
open Surety Surety.Change BookBands Linked
variable (l : Loan String Party) (day : Nat) (m : Moment)

open Net
variable (d : DemandFacts)

local notation "bs" => included l day m l.tranches
local notation "low" => lowerTotal l day m bs
local notation "high" => upperTotal l day m bs

def result (i k : Nat) : Protected :=
  ⟨payable l day d i,payable l day d k - payable l day d i⟩

theorem evaluated (h : Shape l day m) (simple : ∀ b ∈ l.tranches, b.change = none)
    (o : Protected) (ok : Replay.evaluate ⟨l,day,d⟩ = .ok o) :
    o = result l day d low high := by
  simp only [Replay.evaluate,claims_impl] at ok
  cases valid : checkLoan l with
  | error err => simp [valid,bind,Except.bind,Except.mapError] at ok
  | ok u =>
    cases scan : scanSlices l day l.tranches zero with
    | error err => simp [valid,scan,bind,Except.bind,Except.mapError] at ok
    | ok v =>
      obtain ⟨a,b⟩ := scanned l day m h l.tranches simple zero v scan
      simp only [zero,Nat.zero_add] at a b
      simp only [valid,scan,Net.finish,h.standing,bne_self_eq_false,Bool.false_eq_true,if_false,a,b,
        bind,Except.bind,pure,Except.pure] at ok
      cases base : assess l day d ⟨low,0⟩ with
      | error err => simp [base,Except.mapError] at ok
      | ok k =>
        have pass := assess_ok l day d _ _ base
        simp only [assess_principal _ _ _ _ pass] at ok
        by_cases same : high = low
        · rw [same] at ok ⊢
          simp only [if_true,Except.mapError,read_money,Except.ok.injEq] at ok
          exact ok.symm
        · simp only [Amounts.mk.injEq,same,false_and,if_false,Except.mapError,read_money,
            Except.ok.injEq] at ok
          exact ok.symm

def question :=
  let i := payable l day d (total l day m bs true)
  let k := payable l day d (total l day m bs false)
  BookChronology.evidence m day k ⟨k-i,i,i⟩

theorem legal : SuretyConsistency.filingModel.admissible (question l day m d) := Nat.le_refl _

theorem endpoints (active : m.day ≤ day) :
    minimum (question l day m d) = payable l day d low ∧
    maximum (question l day m d) = payable l day d high := by
  obtain ⟨a,b⟩ := Net.totals l day m bs active
  have le := ordered l day d _ _ (ordered_total m day l bs)
  simp only [minimum,maximum,question,BookChronology.evidence,a,b,Nat.add_sub_of_le le,
    Nat.min_eq_right le,Nat.min_self,and_self]
end Due
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
