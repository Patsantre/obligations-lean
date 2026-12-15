import Audit.BookFXRegisterCross
namespace Obligations.Audit.BookFXRegister
open BookChoiceGroups CurrencyClause
open PersonalLiquidationConsistency (Sequence)
open BookRemedyRegister (exampleFile)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option quotPrecheck false



open BookSiteRegister (first second transfer)
def unit : DebtUnit := .conventional "u"
def baseRate : Rate := ⟨7,3,by decide,by decide⟩
def nextRate : Rate := ⟨14,3,by decide,by decide⟩
def rates (r : Rate) : Evidence :=
  ⟨fun _ d => .centralBank (if d < 3 then baseRate else r),fun _ _ _ => .undetermined⟩
def make (t : Terms) : Version :=
  ⟨first,BookSiteRegister.route,2,second,transfer,t,⟨2,3,by decide⟩⟩
def sample (v : Version) : Case := (BookSiteRegister.one,v)
def one := sample (make (indexed (rates baseRate) unit 9))
def changing := sample (make (indexed (rates nextRate) unit 9))
def fixed := sample (make ⟨.equivalent unit {date := fun _ => 2},9,rates nextRate⟩)
def nominal := sample (make ⟨.rubles,21,rates nextRate⟩)
def foreign := sample (make ⟨.foreignPayment "USD" .permittedByLaw {},21,rates nextRate⟩)
def old := sample {one.2 with sent := first}
def unsaid := sample (make ⟨.foreignDebtPaymentUnspecified "USD" {},9,rates nextRate⟩)
def otherBank (v : Version) := sample {v with transfer := ⟨3,1,1,some 3,some 4⟩}
def low : Quote := .pay .rubles 21 (by decide)
def high : Quote := .pay .rubles 42 (by decide)
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Sheet" => fun i j => shared part objected intact yes seq 15 (exampleFile 6)
  none Bill single [] [] i j true (12,15) none





theorem examples105 :
    (Sheet) one [fixed,nominal] ∧ (Sheet) changing [] ∧
    ¬ (Sheet) one [changing] ∧ ¬ (Sheet) one [foreign] ∧
    ¬ (Sheet) one [old] ∧ ¬ (Sheet) one [sample {one.2 with moves := []}] ∧
    ¬ (Sheet) one [sample {one.2 with moves := BookSiteRegister.route.reverse}] ∧
    (Sheet) (otherBank changing.2) [otherBank (make ⟨.rubles,42,rates baseRate⟩)] ∧
    result changing.2 = (.openDate ⟨⟨2,3,by decide⟩,[low,high],none⟩,.dated 3 high) ∧
    result unsaid.2 = (.openDate ⟨⟨2,3,by decide⟩,[.gap,.gap],some .gap⟩,.dated 3 high) ∧
    result old.2 = (.wrongDestination,.wrongDestination) := by
  simp only [← decision105]
  decide

theorem boundary105 :
    (Sheet) one [fixed,nominal] ∧
    (∀ y (pos : 0 < y), conditional (result one.2) (some (.pay .rubles y pos)) ↔
      ∀ d, inside one.2.window d → ∃ a : Rate, (rates baseRate).official unit d = .centralBank a ∧
        9*a.paymentUnits = y*a.debtUnits) ∧
    (result one.2).2 = .dated 3 low ∧
    (result one.2).1 ≠ (result one.2).2 ∧
    conditional (result changing.2) none := by
  obtain ⟨ok,varies,_⟩ := examples105 part objected intact yes seq
  refine ⟨ok,?_,?_,?_,?_⟩
  · intro y pos
    rw [amount105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] []
      one [fixed,nominal] true (12,15) none ok one (by simp) unit (rates baseRate) 9 (by decide) rfl y pos]
    exact and_iff_right (by decide) |>.trans (and_iff_right (by decide))
  · apply (bridge105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] []
      one [fixed,nominal] true (12,15) none ok fixed (by simp) low 3
      ⟨_,rfl,rfl⟩ rfl ⟨by decide,by decide⟩).mpr
    rfl
  · exact (profiles105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] []
      one [fixed,nominal] true (12,15) none ok nominal (by simp)).mpr ⟨by decide,Or.inl rfl⟩
  apply (variation105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] []
    changing [] true (12,15) none varies changing (by simp)).mpr
  refine ⟨by decide,rfl,2,3,⟨by decide,by decide⟩,⟨by decide,by decide⟩,?_⟩
  rw [Ne,answerExact,answerExact,injective]
  decide

end Obligations.Audit.BookFXRegister
