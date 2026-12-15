import Audit.BookTraceLoanAllocatedRange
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

namespace Allocated
open BookBands Linked
variable (l : Loan String Party) (day : Nat) (m : Moment) (b : Tranche)
local notation "shareAt" => portion l day m b
local notation "part" => detailedPart l day m b

variable (out : PostedPayments String Party) (bs : List Tranche) (cap : Nat)
local notation "short" => summaryOf out m day
local notation "prior" => docket out m day cap (bs.bind (tranche l day m))

theorem below_peak {α : Type} (value : α → Nat) (xs : List α) (x : α) (h : x ∈ xs) :
    value x ≤ peak value xs := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [peak]
    rcases List.mem_cons.mp h with rfl|e
    · exact Nat.le_max_left _ _
    exact Nat.le_trans (ih e) (Nat.le_max_right _ _)

theorem prior_lower (active : m.day ≤ day) (plain : ∀ g ∈ l.filings, ordinary g) :
    (short (bs.bind (tranche l day m))).2.1 ≤ lower l day m bs := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have one : (short (tranche l day m x)).2.1 ≤ least l day m x :=
      (floor_le day m l.filings out (line l day m x) _).mpr
        (fun f mem => Nat.le_trans (line_floor l day m x out active plain f)
          (below_peak (fun g => portion l day m x g true) l.filings f mem))
    change (short (tranche l day m x ++ xs.bind (tranche l day m))).2.1 ≤
      least l day m x + lower l day m xs
    rw [summary_join]
    simp only [merge]
    omega

theorem delta (active : m.day ≤ day) (plain : ∀ g ∈ l.filings, ordinary g) :
    minimum prior ≤ minimum (request l day m bs cap) ∧
    maximum (request l day m bs cap) = min cap (maximum prior + lostTotal out m day l bs) := by
  have bal := balance_total out m day l bs
  have low := prior_lower l day m out bs active plain
  rw [(limits l day m bs cap active).1,(limits l day m bs cap active).2]
  change min cap (short (bs.bind (tranche l day m))).2.1 ≤ min cap (lower l day m bs) ∧
    min cap (grossTotal m day l bs) =
      min cap (min cap (Linked.available (short (bs.bind (tranche l day m)))) + lostTotal out m day l bs)
  omega
end Allocated

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
