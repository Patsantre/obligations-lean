import Audit.BookFillPayments
import Audit.BookPaymentTests

namespace Obligations.Audit.BookFill.Tests
open Consistency Composition BookChronology.Tests BookReadings BookSuretyPayment
open PartialPerformanceConsistency (Outcome)

def policy (allows : Bool) (days : List Nat) : BookPayments.Contract :=
  {BookPaymentTests.contract days with
    basis := fun _ => ⟨False,False,fun s _ => allows = true ∧ s = .custom⟩}

def values : Empty → Type := fun _ => Unit
def tail : (k : Empty) → values k := fun _ => ()

theorem testRange (other n : Nat) (allows : Bool) (days : List Nat) :
    let c := policy allows days
    check p 40 other c ⟨none,.prohibited⟩ [suit ⟨7,0⟩ 90] sarbash
      (fullRecord p 40 other c 100 n tail) 100 out cut 13 20 ↔ 10 ≤ n ∧ n ≤ 20 := by
  exact combined p 40 other (policy allows days) ⟨none,.prohibited⟩ [suit ⟨7,0⟩ 90]
    sarbash 100 n out cut 13 20 (by decide) (by rfl) tail

theorem answers (days : List Nat) :
    verdict p 40 (policy true days) = Outcome.acceptanceRequired ∧
    verdict p 40 (policy false days) = Outcome.refusalAllowed ∧
    verdict p 20 (policy false days) = Outcome.outside311 ∧
    verdict BookSuretyPayment.Tests.large 40 (policy false days) = Outcome.outside311 := by
  have act (flag : Bool) : part p 40 (policy flag days) :=
    ⟨⟨id,id⟩,by decide,by decide⟩
  have yes : permit p 40 (policy true days) := ⟨.custom,rfl,rfl⟩
  have no : ¬permit p 40 (policy false days) := by rintro ⟨_,bad,_⟩; contradiction
  have full : ¬part p 20 (policy false days) := fun h => (Nat.lt_irrefl 20) h.2.2
  have over : ¬part BookSuretyPayment.Tests.large 40 (policy false days) :=
    fun h => (show ¬110 < 40 by decide) h.2.2
  simp only [verdict,if_pos (act true),if_pos (act false),if_pos yes,if_neg no,
    if_neg full,if_neg over,true_and]

end Obligations.Audit.BookFill.Tests
