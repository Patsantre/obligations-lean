import Audit.BookTraceLoanLinkedBounds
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
variable (l : Loan String Party) (day : Nat) (m : Moment) (bs : List Tranche)
    (out : PostedPayments String Party)
local notation "short" => summaryOf out m day
local notation "items" => tranche l day m
local notation "part" => detailedPart l day m

def lowerTotal := cost (fun b => (part b).confirmed) bs
def upperTotal := cost (fun b => upper (part b)) bs
def available (s : State) := s.2.2 + s.1

theorem aggregate_floor (active : m.day ≤ day) (plain : ∀ g ∈ l.filings, ordinary g) :
    (short (bs.bind items)).2.1 ≤ lowerTotal l day m bs := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    change (short (items b ++ bs.bind items)).2.1 ≤ (part b).confirmed + lowerTotal l day m bs
    rw [summary_join]
    have h := floor l day m b out active plain
    simp only [merge]
    omega

theorem aggregate_top (enough : ∀ b ∈ bs, upper (part b) ≤ available (short (items b))) :
    upperTotal l day m bs ≤ available (short (bs.bind items)) := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    change upper (part b) + upperTotal l day m bs ≤ available (short (items b ++ bs.bind items))
    rw [summary_join]
    have h := enough b (by simp)
    have g := ih (fun x mem => enough x (List.mem_cons_of_mem _ mem))
    simp only [merge,available] at h g ⊢
    omega

open Security SuretyConsistency
theorem aggregate (active : m.day ≤ day) (plain : ∀ g ∈ l.filings, ordinary g)
    (enough : ∀ b ∈ bs, upper (part b) ≤ available (short (items b)))
    (cap n : Nat) (a : min cap (lowerTotal l day m bs) ≤ n)
    (b : n ≤ min cap (upperTotal l day m bs)) :
    Witness filingModel (docket out m day cap (bs.bind items)) n := by
  have lower := aggregate_floor l day m bs out active plain
  have top := aggregate_top l day m bs out enough
  apply (BookChronology.range ..).mpr
  unfold available at top
  unfold lo hi
  omega
end Linked

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
