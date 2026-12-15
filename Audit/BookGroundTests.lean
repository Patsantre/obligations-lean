import Audit.BookGroundDocket
import Audit.BookGroundDecision
namespace Obligations.Audit.BookGround
open Consistency Composition BookReadings BookChronology BookFill BookFill.ChargeTests
open BookSanctionTests BookFill.Identity BookCoherence BookSuretyPayment
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable (n : Int) (hn : 0 ≤ n ∧ n ≤ 30)
local notation "Small" => instanceAtDate n hn false
local notation "Large" => instanceAtDate n hn true

theorem amounts (i : Bool) (xs : Lawsuits String String) (v : Nat) :
    let t := summaryOf (receive cappedOut 5 (if i then majorSale else partialSale)) endDate
      (if i then 9 else 8) xs
    let a := if i then 300 else 500
    reachable (instanceAtDate n hn i) xs v ↔ lo a t ≤ v ∧ v ≤ hi a t := by
  cases i <;> exact reachable_exact _ _ _

theorem choices105 (v : Nat) :
    (reachable Small [suit] v ↔ 400 ≤ v ∧ v ≤ 500) ∧
    (reachable Small [ChargeTests.later] v ↔ v = 500) ∧
    (reachable Large [ChargeTests.later] v ↔ v = 300) ∧
    (reachable Small [] v ↔ v = 0) := by
  have one := amounts n hn false [suit] v
  have two := amounts n hn false [ChargeTests.later] v
  have three := amounts n hn true [ChargeTests.later] v
  have four := amounts n hn false [] v
  change _ ↔ 400 ≤ v ∧ v ≤ 500 at one
  change _ ↔ 500 ≤ v ∧ v ≤ 500 at two
  change _ ↔ 300 ≤ v ∧ v ≤ 300 at three
  change _ ↔ 0 ≤ v ∧ v ≤ 0 at four
  exact ⟨one,two.trans (by omega),three.trans (by omega),four.trans (by omega)⟩

theorem gaps105 :
    explicitGap Small [suit] ∧ ¬ explicitGap Small [ChargeTests.later] ∧
    ¬ explicitGap Small [] := by
  refine ⟨(gap_exact Small [suit]).mpr ⟨400,500,(choices105 n hn 400).1.mpr (by decide),
    (choices105 n hn 500).1.mpr (by decide),by decide⟩,?_,?_⟩
  · rw [gap_exact]
    rintro ⟨x,y,h,g,ne⟩
    exact ne (((choices105 n hn x).2.1.mp h).trans ((choices105 n hn y).2.1.mp g).symm)
  rw [gap_exact]
  rintro ⟨x,y,h,g,ne⟩
  exact ne (((choices105 n hn x).2.2.2.mp h).trans ((choices105 n hn y).2.2.2.mp g).symm)

theorem no_constant :
    ¬ feasible Small (fun _ _ => ()) (fun _ _ => True) := by
  rintro ⟨m,h,_⟩
  obtain ⟨w,ok,_⟩ := h
  exact (variable_archive n hn).2 ⟨(one_archive105 Small).1,w,ok⟩

theorem no_empty {I C E H K T : Type} {V : K → Type}
    (refs : I → RegistryIdentity.Reference C E) (p : Plan refs H K V)
    (tag : Assessment H Unit → K → T) (r : Profile) :
    ¬ certified refs p tag r (fun _ => False) := by
  rintro ⟨⟨_,bad⟩,_⟩
  exact bad
end Obligations.Audit.BookGround
