import Audit.BookTraceLoanAllocatedGrid
import Audit.BookBandsMerged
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
open BookBands Linked
variable (l : Loan String Party) (day : Nat) (m : Moment) (bs : List Tranche) (cap : Nat)

def amount (certain : Bool) (b : Tranche) :=
  merged (terms l) l.key b.number .principal (period l day m b) day m l.filings
    (balance l day m b) certain

def total (certain : Bool) := cost (amount l day m certain) bs

theorem totals (active : m.day ≤ day) :
    total l day m bs true = lowerTotal l day m bs ∧
    total l day m bs false = upperTotal l day m bs := by
  induction bs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    have e : amount l day m true b = (detailedPart l day m b).confirmed ∧
        amount l day m false b = upper (detailedPart l day m b) :=
      merged_exact _ _ _ _ _ _ _ _ _ active
    simp only [total,lowerTotal,upperTotal,cost] at ih ⊢
    rw [e.1,e.2,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

def state : State :=
  let firm := total l day m bs true
  ⟨total l day m bs false - firm,firm,firm⟩

def request := evidence m day cap (state l day m bs)

theorem valid : SuretyConsistency.filingModel.admissible (request l day m bs cap) :=
  Nat.le_refl _

theorem limits (active : m.day ≤ day) :
    minimum (request l day m bs cap) = min cap (lowerTotal l day m bs) ∧
    maximum (request l day m bs cap) = min cap (upperTotal l day m bs) := by
  obtain ⟨a,b⟩ := totals l day m bs active
  simp only [minimum,maximum,request,BookChronology.evidence,state,a,b,
    Nat.add_sub_of_le (ordered_total m day l bs),and_self]

theorem range_exact (active : m.day ≤ day) (n : Nat) :
    Witness SuretyConsistency.filingModel (request l day m bs cap) n ↔
      min cap (lowerTotal l day m bs) ≤ n ∧ n ≤ min cap (upperTotal l day m bs) := by
  rw [← (limits l day m bs cap active).1,← (limits l day m bs cap active).2]
  exact BookChronology.range m day cap (state l day m bs) n

theorem refines (active : m.day ≤ day) :
    minimum (Allocated.request l day m bs cap) ≤ minimum (request l day m bs cap) ∧
    maximum (request l day m bs cap) ≤ maximum (Allocated.request l day m bs cap) := by
  obtain ⟨a,b⟩ := limits l day m bs cap active
  obtain ⟨c,d⟩ := Allocated.limits l day m bs cap active
  obtain ⟨e,_,g⟩ := Allocated.bounds l day m bs active
  rw [a,b,c,d]
  omega

end Net

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
