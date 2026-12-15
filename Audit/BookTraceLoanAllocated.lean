import Audit.BookTraceLoanTimingSplit
import Audit.BookTraceLoanCapacityTotal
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

def peak {α : Type} (value : α → Nat) : List α → Nat
  | [] => 0
  | a::xs => max (value a) (peak value xs)

theorem peak_le {α : Type} (value : α → Nat) (xs : List α) (n : Nat)
    (h : ∀ a ∈ xs, value a ≤ n) : peak value xs ≤ n := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    exact Nat.max_le.mpr ⟨h a (by simp),ih fun x e => h x (List.mem_cons_of_mem _ e)⟩

def least := peak (fun f => shareAt f true) l.filings
def volume (certain : Bool) := cost (fun f => shareAt f certain) l.filings

theorem floor_bound (active : m.day ≤ day) : least l day m b ≤ (part).confirmed :=
  peak_le _ _ _ (fun f h => low l day m b f active h)

theorem firm_bound (active : m.day ≤ day) : (part).confirmed ≤ volume l day m b true := by
  unfold detailedPart
  rw [confirmed_count]
  have e := congr_count (balance l day m b).past (fun j _ =>
    linked_union (terms l) l.key b.number .principal (period l day m b) day m l.filings
      (balance l day m b) true j active)
  rw [e]
  apply cost_bound l.filings _ (fun f j => linkedUnit (terms l) l.key b.number .principal
    (period l day m b) day m l.filings (balance l day m b) true j f)
  intro g _
  unfold portion
  rw [share_count _ _ _ _ _ _ _ _ _ _ _ active]
  exact Nat.le_refl _

theorem possible_bound (active : m.day ≤ day) : upper part ≤ volume l day m b false :=
  high l day m b active

variable (bs : List Tranche)
def lower := cost (least l day m) bs
def sum (certain : Bool) := cost (fun t => volume l day m t certain) bs

theorem bounds (active : m.day ≤ day) :
    lower l day m bs ≤ lowerTotal l day m bs ∧
    lowerTotal l day m bs ≤ sum l day m bs true ∧
    upperTotal l day m bs ≤ sum l day m bs false := by
  induction bs with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  | cons x xs ih =>
    exact ⟨Nat.add_le_add (floor_bound l day m x active) ih.1,
      Nat.add_le_add (firm_bound l day m x active) ih.2.1,
      Nat.add_le_add (possible_bound l day m x active) ih.2.2⟩
end Allocated

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
