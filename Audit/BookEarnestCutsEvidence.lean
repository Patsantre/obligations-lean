import Audit.BookEarnestCutsFile
namespace Obligations.Audit.BookEarnestCuts
open EarnestMoney EarnestMoney.Settlement SecurityPayment
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

def reading (e : Evidence) (t : Surety.Moment) :=
  (BookEarnest.view e.finding t).getD ((BookEarnest.view e.writing t).getD .unclear)

theorem assessed (e : Evidence) (t : Surety.Moment) (h : t.before ⟨43,1⟩ = false) :
    kind e t = classify 50 (Purpose.price (Key := Nat)) (reading e t) := by
  have a := (sale e).priceAssessment ⟨43,1⟩ t [(⟨101,7,1,2,⟨43,1⟩,50,.underClause⟩)]
    50 h rfl rfl (by change (1 : Nat) ≠ 2; decide) rfl
  rw [kind,a]
  simp only [Except.map,sale,(BookEarnest.reads e t).2,reading]
  cases (BookEarnest.view e.finding t).getD ((BookEarnest.view e.writing t).getD .unclear) <;> rfl

def revised : Evidence := {source with finding := some (⟨46,1⟩,.advance)}

theorem audit :
    kind source ⟨43,1⟩ = .ok .advance ∧ kind source ⟨44,1⟩ = .ok .earnest ∧
    kind revised ⟨44,1⟩ = .ok .earnest ∧ kind revised ⟨46,1⟩ = .ok .advance ∧
    closeContract (sale revised) ⟨101,⟨45,1⟩,.nonperformance (some 1)⟩
      (BookDouble.facts .ordinary (some true) none) ⟨46,1⟩ = .ok (some (.outside381 .advance)) := by
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  rw [assessed source _ (by decide)]
  exact presumption 50 (by decide)

def preliminary (a : Option Bool) := {(sale source) with purpose := .conclude 102 a}

theorem purpose :
    ((preliminary (some true)).assess ⟨44,1⟩).map Qualification.kind = kind source ⟨44,1⟩ ∧
    ((preliminary (some false)).assess ⟨44,1⟩).map Qualification.kind =
      ((BookEarnest.preliminary (some false)).assess ⟨1,1⟩).map Qualification.kind ∧
    (preliminary none).assess ⟨44,1⟩ = .error .specialLaw ∧
    onConclusion (.conclude (102 : Nat) (some true)) .earnest false .interpretationRequired =
      .error .disposition := by
  rw [BookEarnest.preliminary_test.2.1]
  exact ⟨rfl,rfl,rfl,rfl⟩

def halfResult (base lost award : Nat) (original : Bool) :=
  let d : Penalty.Decision := ⟨base,base,award⟩
  (BookDouble.losses base lost d (some (if original then .deposit else .awardedSanction))).map
    (BookDouble.economic true base base award)

theorem totals (base lost award : Nat) :
    halfResult base lost award true = .ok (award + (lost-base)) ∧
    halfResult base lost award false = .ok (max award lost) :=
  BookDouble.outcomes true base base lost ⟨base,base,award⟩

end Obligations.Audit.BookEarnestCuts
