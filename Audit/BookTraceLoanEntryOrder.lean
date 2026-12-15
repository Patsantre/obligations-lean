import Audit.BookTraceLoanIntegrity
import Audit.BookBandsLifecycle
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

namespace Normal
open Surety
def code (a b : Nat) := (a+b)*(a+b) + a

theorem smaller {a b c d : Nat} (h : a+b < c+d) : code a b < code c d := by
  have sq := Nat.mul_le_mul h h
  change (a+b+1)*(a+b+1) ≤ (c+d)*(c+d) at sq
  rw [Nat.succ_mul,Nat.mul_succ] at sq
  unfold code
  omega

theorem code_inj {a b c d : Nat} (eq : code a b = code c d) : a = c ∧ b = d := by
  have n : ¬ a+b < c+d := fun h => (Nat.ne_of_lt (smaller h)) eq
  have m : ¬ c+d < a+b := fun h => (Nat.ne_of_lt (smaller h)) eq.symm
  have e : a+b = c+d := by omega
  unfold code at eq
  rw [e] at eq
  omega

def route : FilingRoute → Nat
  | .court => 0
  | .suretyInsolvencyRegister => 1
  | .suretyLiquidationCommission => 2
  | .mandatoryPretrialClaim => 3
  | .informalDemand => 4

theorem route_inj {a b : FilingRoute} (h : route a = route b) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

def rank (x : Entry) :=
  code (code x.number (route x.mark.route))
    (code (code x.mark.time.day x.mark.time.withinDay) (code x.mark.part.first x.mark.part.past))

theorem rank_inj {a b : Entry} (h : rank a = rank b) : a = b := by
  rcases a with ⟨_,⟨⟨_,_⟩,_,⟨_,_⟩⟩⟩
  rcases b with ⟨_,⟨⟨_,_⟩,_,⟨_,_⟩⟩⟩
  simp only [rank] at h
  obtain ⟨left,right⟩ := code_inj h
  obtain ⟨rfl,e⟩ := code_inj left
  obtain rfl := route_inj e
  obtain ⟨time,span⟩ := code_inj right
  obtain ⟨rfl,rfl⟩ := code_inj time
  obtain ⟨rfl,rfl⟩ := code_inj span
  rfl
end Normal
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
