import Audit.BookTraceTestSix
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


open Identity
variable {r : Profile} {I : Type}
variable (src : I → Origin.Source Party r)
local notation "DS" => Sales.Timed.revised (books (original src)) (correction src)
local notation "F" => family DS everywhere
local notation "U" => point (I := Copy src) (P := Party) (r := r)
local notation "Plans" => fun i => planOf (expanded DS i)

local notation "B" => expanded DS
variable (choose : Selection) (f : Question → Reply)

theorem gap_at (u : Request) :
    Universal.hasGap (issue u) ↔ minimum u < maximum u := by
  rcases u with ⟨⟨amount,l,h,c⟩,⟨d,w⟩,⟨day,m⟩,⟨⟩⟩
  have eq := uncertain ⟨d,w⟩ day amount ⟨c,l,h⟩
  constructor
  · rintro ⟨⟨⟩,g⟩
    exact eq.mp g
  exact fun lt => ⟨(),eq.mpr lt⟩

theorem endpoints_global (ok : sound f) (base : certifiedBy src f) :
    ∃ low high, (sound low ∧ certifiedBy src low) ∧ (sound high ∧ certifiedBy src high) ∧
      ∀ v : Version (Copy src) Party,
        let u := requestAt ((B) v) v.2
        low (issue u) = decisionOf (minimum u) ∧ high (issue u) = decisionOf (maximum u) ∧
        (Universal.hasGap (issue u) ↔ low (issue u) ≠ high (issue u)) := by
  refine ⟨changeLaw minimum f,changeLaw maximum f,⟨changed_sound _ ok,reselect _ _ _ base⟩,
    ⟨changed_sound _ ok,reselect _ _ _ base⟩,?_⟩
  intro v
  let u := requestAt ((B) v) v.2
  have valid : u.history.lower ≤ u.history.upper :=
    (summary_ok ((B) v).out ((B) v).cut ((B) v).day v.2).2
  have le : minimum u ≤ maximum u := by
    unfold minimum maximum
    omega
  have a : award minimum u = minimum u := by unfold award; omega
  have b : award maximum u = maximum u := by unfold award; omega
  dsimp only
  rw [changed_issue,changed_issue,a,b,gap_at]
  refine ⟨rfl,rfl,?_⟩
  exact ⟨fun lt e => Nat.ne_of_lt lt (decision_inj e),
    fun ne => Nat.lt_of_le_of_ne le (fun e => ne (congrArg decisionOf e))⟩

end OriginTrace
end Obligations.Audit.BookFill.Intake
