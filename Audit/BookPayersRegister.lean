import Audit.BookPayersDated
namespace Obligations.Audit.BookPayers
open IndependentGuarantee.Variation ReturnCapacity

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
open ReturnRegister
variable (ls : List (RecoveryLine K)) (cs : List (Row K)) (t : Moment)


def attainable (i : K) (x y : Nat) :=
  ∃ ps, Legal ls cs ps ∧ received ps .principal i = x ∧ received ps .surety i = y

def pool := sum (cap ls cs t) (ids ls cs)
def principal := paidBy (free cs) .principal
def surety := paidBy (free cs) .surety

theorem projection (date : singleDate cs t) (i : K) (x y : Nat) :
    attainable ls cs i x y ↔ namedOK ls cs ∧
    possible (ids ls cs) (cap ls cs t) (principal cs) (surety cs) i x y := by
  constructor
  · rintro ⟨ps,law,a,b⟩
    have h := (legal ls cs t date ps law.1).mp law
    exact ⟨h.1,_,_,⟨shares _ _ _ law.1 .principal,shares _ _ _ law.1 .surety,h.2⟩,a,b⟩
  rintro ⟨valid,a,b,⟨ha,hb,l⟩,ax,by'⟩
  let z := fun w : Reimburser => match w with | .principal => a | .surety => b
  have good : ∀ w, part (ids ls cs) (paidBy (free cs) w) (z w) := by
    intro w;cases w
    · exact ha
    exact hb
  obtain ⟨ps,acc,eq⟩ := distribute _ _ (nodup _) z good
  have e : received ps .principal = a := eq _
  have f : received ps .surety = b := eq _
  refine ⟨ps,(legal ls cs t date ps acc).mpr ⟨valid,by rw [e,f];exact l⟩,?_,?_⟩
  · rw [e,ax]
  rw [f,by']

theorem exact (date : singleDate cs t) (i : K) (m : i ∈ ids ls cs) (x y : Nat) :
    attainable ls cs i x y ↔ namedOK ls cs ∧
      bounds (pool ls cs t) (cap ls cs t i) (principal cs) (surety cs) x y := by
  rw [projection ls cs t date,range_iff (ids ls cs) _ _ (nodup _) m]
  rfl

end Obligations.Audit.BookPayers
