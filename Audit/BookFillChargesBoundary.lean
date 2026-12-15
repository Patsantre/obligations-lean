import Audit.BookFillChargesProgram
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
  (p : ConsecutivePayments Id Party) (q : BookSanctions.Case Id Party)
  (terms : Terms) (xs : Lawsuits Id Party)
variable (b other : Nat) (c : BookPayments.Contract) (a : Nat)
  (out : PostedPayments Id Party) (cut : Moment) (day amount : Nat)
variable (s : Supply Id Party (fields Id Party V) afterCharges)
local notation "D" => rest terms (plus p b other c (withCharges p q s))
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p out a b other cut day amount D

theorem mismatch (ok : BookSanctions.valid q) (ord : b ≤ a) (lastOK : matchesLast p out b)
    (bad : nextBase p q ≠ dueBase (principal p - min p.suretyPayment.amount b))
    (o : Full (fields Id Party V)) :
    ¬twelve p q terms xs b other c a out cut day amount o := by
  intro w
  exact bad ((twelve_exact _ _ _ _ _ _ _ _ _ _ _ _ ok ord lastOK _).mp w).1.2

theorem no_extension (ok : BookSanctions.valid q) (ord : b ≤ a) (lastOK : matchesLast p out b)
    (bad : nextBase p q ≠ dueBase (principal p - min p.suretyPayment.amount b)) :
    ¬works R (BookColumns.plan R W) (histories cut day) q.reading := by
  intro w
  have test := (all_paragraphs (location p cut day D) (BookColumns.plan R W)
    (histories cut day) q.reading).mp w
  exact bad ((twelve_all p q terms b other c a out cut day amount s ok ord lastOK).mp test).1.2

theorem remaining_exact (u : Paragraph) : leftOver u = true ↔ afterCharges u := by
  unfold leftOver afterCharges afterReview afterTariff exceptFor
  split
  · exact iff_of_false (by decide) (fun h => h.1.1.2 rfl)
  · exact iff_of_false (by decide) (fun h => h.1.2 rfl)
  · exact iff_of_false (by decide) (fun h => h.2 rfl)
  rename_i h g j
  rw [exact_count]
  exact ⟨fun e => ⟨⟨⟨e,fun eq => by subst u; exact h (by decide) rfl⟩,
    fun eq => by subst u; exact g (by decide) rfl⟩,fun eq => by subst u; exact j (by decide) rfl⟩,
    fun e => e.1.1.1⟩

end Obligations.Audit.BookFill

namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology
open BookPaymentLiabilityTests (c)

def shortPay := {pay with suretyPayment := ⟨2,999⟩}
def shortOut := finish shortPay ⟨999,0,0⟩

theorem difference :
    shortPay.post = .ok shortOut ∧ BookSuretyPayment.matchesLast shortPay shortOut 2000 ∧
    postedBase shortPay shortOut = some 1001 ∧ nextBase shortPay (ctx policy) = some 1000 ∧
    ∀ o : BookSuretyPayment.Full (fields String String Tests.values),
      ¬twelve shortPay (ctx policy) ⟨none,.prohibited⟩ [suit] 2000 100 c 2100 shortOut cut 7 1001 o := by
  refine ⟨by rfl,by rfl,by rfl,by rfl,?_⟩
  apply mismatch _ _ _ _ _ _ _ _ _ _ _ _ checked (by decide) (by rfl)
  change some 1000 ≠ some 1001
  decide

end Obligations.Audit.BookFill.ChargeTests
