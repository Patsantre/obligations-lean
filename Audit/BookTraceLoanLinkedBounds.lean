import Audit.BookTraceLoanLinkedSolved
import Audit.BookBandsLinkedStep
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

namespace Linked
open BookBands
variable (l : Loan String Party) (day : Nat) (m : Moment) (b : Tranche)
    (out : PostedPayments String Party) (active : m.day ≤ day)
    (plain : ∀ g ∈ l.filings, ordinary g)

theorem line_floor (active : m.day ≤ day) (plain : ∀ g ∈ l.filings, ordinary g)
    (f : Submission String Party) :
    (summaryOf out m day (line l day m b f)).2.1 ≤ portion l day m b f true := by
  have empty : (summaryOf out m day []).2.1 = 0 := rfl
  unfold line
  split
  · rw [empty]; exact Nat.zero_le _
  split
  · rename_i r order _proc stamp
    let s : Surety.Filing String Party := ⟨f.debt,f.undertaking,f.claimant,f.respondent,
      ⟨f.filedOn,order⟩,r,portion l day m b f false⟩
    have e := one_floor out m day s
    by_cases same : s.atTime = m
    · exact Nat.le_trans (Nat.le_of_eq (e.2 same)) (Nat.zero_le _)
    exact Nat.le_trans e.1 (fixed_share (terms l) l.key b.number .principal (period l day m b)
      day m l.filings (balance l day m b) f active plain order stamp same)
  · rw [empty]; exact Nat.zero_le _

theorem floor (active : m.day ≤ day) (plain : ∀ g ∈ l.filings, ordinary g) :
    (summaryOf out m day (tranche l day m b)).2.1 ≤ (detailedPart l day m b).confirmed :=
  (floor_le day m l.filings out (line l day m b) _).mpr
    fun f mem => Nat.le_trans (line_floor l day m b out active plain f) (low l day m b f active mem)

theorem exact_range (active : m.day ≤ day) (plain : ∀ g ∈ l.filings, ordinary g) (cap : Nat) :
    BookBands.sound (terms l) l.key b.number .principal (period l day m b) day m l.filings
      (balance l day m b) out cap (line l day m b) ↔
      min cap (upper (detailedPart l day m b)) ≤ hi cap (summaryOf out m day (tranche l day m b)) := by
  rw [← BookBands.endpoints]
  have ok := floor l day m b out active plain
  exact ⟨fun h => h.2,fun h => ⟨by
    change min cap (summaryOf out m day (tranche l day m b)).2.1 ≤ min cap (detailedPart l day m b).confirmed
    omega,h⟩⟩
end Linked

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
