import Audit.BookPayersTest
namespace Obligations.Audit.BookPayers
open IndependentGuarantee.Variation ReturnCapacity

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
open ReturnRegister
variable (ls : List (RecoveryLine K)) (cs : List (Row K)) (t : Moment)


open PaymentAllocation
def scheduled (i j : K) (facts : BookImpute.Pair) (x : Nat) :=
  ∃ o, BookImpute.choose facts = .ok o ∧
    o.Allows ⟨cap ls cs t i,cap ls cs t j⟩ (principal cs) ⟨x,principal cs-x⟩

def ranked (i j : K) (facts : BookImpute.Pair) (x : Nat) :=
  ∃ ps o, Legal ls cs ps ∧ BookImpute.choose facts = .ok o ∧
    o.Allows ⟨cap ls cs t i,cap ls cs t j⟩ (principal cs)
      ⟨received ps .principal i,received ps .principal j⟩ ∧
    received ps .principal i = x

theorem order_iff (date : singleDate cs t) (i j : K) (two : ids ls cs = [i,j])
    (alone : surety cs = 0) (facts : BookImpute.Pair) (x : Nat) :
    ranked ls cs t i j facts x ↔ namedOK ls cs ∧ scheduled ls cs t i j facts x := by
  have pair (ps : List (Posting K)) (law : Legal ls cs ps) :
      received ps .principal i + received ps .principal j = principal cs := by
    have a := (shares _ _ _ law.1 .principal).1
    simpa [two,sum,principal] using a
  constructor
  · rintro ⟨ps,o,h,ch,ok,rfl⟩
    have eq := pair ps h
    refine ⟨((legal ls cs t date ps h.1).mp h).1,o,ch,?_⟩
    rw [show principal cs - received ps .principal i = received ps .principal j by omega]
    exact ok
  rintro ⟨h,o,ch,ok⟩
  have m : i ∈ ids ls cs := by simp [two]
  have b : bounds (pool ls cs t) (cap ls cs t i) (principal cs) (surety cs) x 0 := by
    have a : x ≤ cap ls cs t i := ok.1
    have z : principal cs - x ≤ cap ls cs t j := ok.2.1
    have e : x + (principal cs - x) = principal cs := ok.2.2.1
    simp [bounds,pool,two,sum,alone]
    omega
  obtain ⟨ps,law,e,_⟩ := (exact ls cs t date i m x 0).mpr ⟨h,b⟩
  have l := pair ps law
  refine ⟨ps,o,law,ch,?_,e⟩
  rw [e,show received ps .principal j = principal cs - x by omega]
  exact ok

theorem determined (i j : K) (facts : BookImpute.Pair) (x y : Nat)
    (a : scheduled ls cs t i j facts x) (b : scheduled ls cs t i j facts y) : x = y := by
  obtain ⟨o,u,h⟩ := a
  obtain ⟨w,v,g⟩ := b
  cases u.symm.trans v
  exact congrArg Amounts.first (o.shares_unique _ _ _ _ h g)

end Obligations.Audit.BookPayers
