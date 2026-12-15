import Audit.BookTraceAward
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
variable {r : Profile} (d : Identity.Case Id Party r) (xs : Lawsuits Id Party)
  (choose : Selection) (f : Question → Reply)

theorem rechoose (y : (planOf d).Result) (base : runAt d xs y)
    (e : ∀ q, f (query d xs q) = reply d y q) :
    ∃ z, runAt d xs z ∧
      (planOf d).ledger z .surviving = some (award choose (requestAt d xs)) ∧
      ∀ q, changeLaw choose f (query d xs q) = reply d z q := by
  have ok : SuretyConsistency.filingModel.admissible (requestAt d xs) :=
    (summary_ok d.out d.cut d.day xs).2
  obtain ⟨z,run,values,keep⟩ := replace_value d xs _ (award_ok choose _ ok) y base
  have n : (planOf d).ledger z .surviving = some (award choose (requestAt d xs)) :=
    values .surviving
  refine ⟨z,run,n,?_⟩
  intro q
  by_cases h : q = paragraph .suit
  · subst q
    rw [suit_reply d xs z run.1,n,on_issue]
    rfl
  rw [keep q h,changeLaw,dif_neg (off_issue d xs q h),e]

theorem same_request (b : Identity.Case Id Party r) (ys : Lawsuits Id Party)
    (eq : query d xs (paragraph .suit) = query b ys (paragraph .suit)) :
    requestAt d xs = requestAt b ys := by
  have inj (a b : Request) (same : issue a = issue b) : a = b := by
    unfold issue at same
    injection same
  exact inj _ _ eq

theorem unchanged_field (x y : (planOf d).Result) (wx : runAt d xs x) (wy : runAt d xs y)
    (k : Key) (off : k ≠ .surviving) : (planOf d).ledger x k = (planOf d).ledger y k := by
  have e (c : Cash) := (ledger_value d xs x wx.1 c).trans (ledger_value d xs y wy.1 c).symm
  cases k
  · exact e .credit
  · exact e .excess
  · exact e .repeated
  · exact e .closing
  · exact e .untouched
  · contradiction

end OriginTrace
end Obligations.Audit.BookFill.Intake
