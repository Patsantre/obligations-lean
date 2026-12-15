import Audit.BookIdentityDelta
namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology Consistency BookSuretyPayment Portfolio
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
open Composition Identity

theorem same_bank_inputs (xs ys : Lawsuits String String) :
    query (casePair false) xs bank20 = query (casePair true) ys bank20 ∧
    query (casePair false) xs bank22 = query (casePair true) ys bank22 := by
  have one := bank_queries true true true true .deathFirst 0 100 8 500 300 partialSale accountMinor
    minor resaleMinor registeredMinor (by rfl) (by decide) xs
  have two := bank_queries false false false false .liquidationFirst 30 200 9 300 700 majorSale accountMajor
    laterSale resaleMajor registeredMajor (by rfl) (by decide) ys
  exact ⟨one.1.trans two.1.symm,one.2.trans two.2.symm⟩

theorem bank_conflict (xs ys : Lawsuits String String)
    (y : (planOf (casePair false)).Result) (z : (planOf (casePair true)).Result)
    (w : Witness (planOf (casePair false)).model ((planOf (casePair false)).view xs) y)
    (v : Witness (planOf (casePair true)).model ((planOf (casePair true)).view ys) z) :
    ¬ (shareAt (casePair false) y = shareAt (casePair true) z ∧
       chargeAt (casePair false) y = chargeAt (casePair true) z) := by
  have one : requiresDelta (casePair false) 0 := observedDelta true true true true .deathFirst 0 100 8 500 300 partialSale accountMinor
    minor resaleMinor registeredMinor (by rfl) (by decide)
  have two : requiresDelta (casePair true) 30 := observedDelta false false false false .liquidationFirst 30 200 9 300 700 majorSale accountMajor
    laterSale resaleMajor registeredMajor (by rfl) (by decide)
  intro both
  have impossible := same_delta one two xs ys y z w v both.1 both.2
  omega

end Obligations.Audit.BookFill.ChargeTests
