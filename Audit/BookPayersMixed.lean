import Audit.BookPayersCases
namespace Obligations.Audit.BookPayers
open IndependentGuarantee.Variation ReturnCapacity

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
open ReturnRegister
variable (ls : List (RecoveryLine K)) (cs : List (Row K)) (t : Moment)


theorem mixed (date : singleDate cs t) (i : K) (m : i ∈ ids ls cs)
    (ok : namedOK ls cs) (full : principal cs + surety cs = pool ls cs t)
    (p : 0 < principal cs) (s : 0 < surety cs)
    (here : 0 < cap ls cs t i) (others : cap ls cs t i < pool ls cs t) :
    (∀ ps, Legal ls cs ps → received ps .principal i + received ps .surety i = cap ls cs t i) ∧
    ∃ ps qs, Legal ls cs ps ∧ Legal ls cs qs ∧
      received ps .principal i < received qs .principal i ∧
      received qs .surety i < received ps .surety i := by
  have fixedTotal (x y : Nat) (h : attainable ls cs i x y) : x+y = cap ls cs t i := by
    have b := ((exact ls cs t date i m x y).mp h).2
    unfold bounds at b
    omega
  refine ⟨fun ps law => fixedTotal _ _ ⟨ps,law,rfl,rfl⟩,?_⟩
  let k := cap ls cs t i
  have left : attainable ls cs i (k - surety cs) (min k (surety cs)) :=
    (exact ls cs t date i m _ _).mpr ⟨ok,by unfold bounds; dsimp [k];omega⟩
  have right : attainable ls cs i (min k (principal cs)) (k - principal cs) :=
    (exact ls cs t date i m _ _).mpr ⟨ok,by unfold bounds; dsimp [k];omega⟩
  obtain ⟨ps,l,a,b⟩ := left
  obtain ⟨qs,r,c,d⟩ := right
  refine ⟨ps,qs,l,r,?_⟩
  dsimp [k] at *
  omega

end Obligations.Audit.BookPayers
