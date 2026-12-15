import Audit.BookTraceLoanAllocated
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

theorem ordered (active : m.day ≤ day) (f : Submission String Party) :
    shareAt f true ≤ shareAt f false := by
  unfold portion
  rw [share_count _ _ _ _ _ _ _ _ _ _ _ active,share_count _ _ _ _ _ _ _ _ _ _ _ active]
  apply mono_count
  have lift (z : Weight) (h : BookBands.accepts true z) : BookBands.accepts false z :=
    Or.inl (h.elim id fun e => by cases e.1)
  rintro i _ ⟨inside,⟨a,p,q⟩,e⟩
  refine ⟨inside,⟨a,p,lift _ q⟩,e.imp_right ?_⟩
  rintro ⟨g,mem,x,y,z⟩
  exact ⟨g,mem,x,y,lift _ z⟩

theorem cost_le {α : Type} (xs : List α) (v w : α → Nat) (ok : ∀ a, v a ≤ w a) :
    cost v xs ≤ cost w xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih => exact Nat.add_le_add (ok a) ih

variable (bs : List Tranche) (cap : Nat)

theorem volumes (active : m.day ≤ day) :
    sum l day m bs true ≤ sum l day m bs false :=
  cost_le bs _ _ fun t => cost_le l.filings _ _ (ordered l day m t active)

def state : State :=
  ⟨sum l day m bs false - sum l day m bs true,lower l day m bs,sum l day m bs true⟩

def request := evidence m day cap (state l day m bs)

theorem admissible (active : m.day ≤ day) :
    SuretyConsistency.filingModel.admissible (request l day m bs cap) :=
  Nat.le_trans (bounds l day m bs active).1 (bounds l day m bs active).2.1

theorem limits (active : m.day ≤ day) :
    minimum (request l day m bs cap) = min cap (lower l day m bs) ∧
    maximum (request l day m bs cap) = min cap (sum l day m bs false) := by
  refine ⟨rfl,?_⟩
  change min cap (sum l day m bs true + (sum l day m bs false - sum l day m bs true)) = _
  rw [Nat.add_sub_of_le (volumes l day m bs active)]

theorem full_range (active : m.day ≤ day) (n : Nat)
    (lo : min cap (lowerTotal l day m bs) ≤ n)
    (hi : n ≤ min cap (upperTotal l day m bs)) :
    Witness SuretyConsistency.filingModel (request l day m bs cap) n := by
  obtain ⟨a,_,b⟩ := bounds l day m bs active
  have v := volumes l day m bs active
  apply (BookChronology.range ..).mpr
  simp only [BookChronology.lo,BookChronology.hi,state]
  omega

end Allocated

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
