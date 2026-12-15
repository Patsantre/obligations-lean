import Audit.BookFundingGap
import Audit.ActFundingReadingTests

namespace Obligations.Audit.BookFundingTests
open Consistency Composition BookReadings ActFundingTests ActPaymentModel

def terms : Terms := ⟨none,.prohibited⟩
def test (p : Profile) : Assessment (Files String String Bool Unit) Profile :=
  ⟨mixed,⟨4,0⟩,⟨4,0⟩,p⟩

abbrev model := fundedModel route [partialWire] Unit

theorem primary :
    ∃ out, Witness model (test sarbash) out ∧
      (out true).2 () = none ∧
      ∃ v, (out false).2 () = some v ∧ v.cash = 6 ∧
        postingAt route [partialWire] (test sarbash) false () v := by
  obtain ⟨out,w⟩ := funded_joint route [partialWire] (test sarbash) (admissible .bookGap)
  have no := (gap_iff_missing route [partialWire] (test sarbash) true () out w).mp trivial
  have clear : ¬court.model.gap (courtInput (test sarbash) false () terms) () := by
    intro gap
    have e : 40 = 1 := gap.1
    contradiction
  obtain ⟨v,h,p⟩ := (posted_iff _ _ _ false () out w terms).mp clear
  exact ⟨out,w,no,v,h,p.1,p⟩

theorem alternative :
    let b := test {sarbash with keepMinimum := true}
    ∃ out, Witness model b out ∧ ∃ v, (out true).2 () = some v ∧
      postingAt route [partialWire] b true () v := by
  intro b
  obtain ⟨out,w⟩ := funded_joint route [partialWire] b (admissible .keepMinimum)
  refine ⟨out,w,(posted_iff _ _ _ true () out w terms).mp ?_⟩
  intro gap
  have e : Penalty.MinimumUnitReading.keepMinimum = .bookGap := gap.2.2
  contradiction

end Obligations.Audit.BookFundingTests
