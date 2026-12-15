import Audit.BookReceiptTable
namespace Obligations.Audit.BookReceipt
open Consistency Composition

open ProperRecipient RecipientPayment RecipientConsistency PaymentAllocation
variable {K P I : Type} {s : Sales K P I} {t : Tender s}

open BookWireTests (sales opening)
def person (seller : Bool) : Tender sales :=
  ⟨.first,if seller then sales.seller else "курьер",
    {basis := .simplePaperFromAgent,identityProvedOn := some 1}⟩

def splitRoute (a : Authority) : Route :=
  ⟨⟨2,150⟩,a,[⟨4,60⟩,⟨3,50⟩,⟨4,40⟩],by decide,by simp [List.forall_mem_cons]⟩

def disputed := splitRoute (.formerPower false .neitherKnewNorShouldHaveKnown)

theorem later_agreement :
    report disputed 1 (person false) = some 0 ∧ report disputed 2 (person false) = none ∧
    report disputed 3 (person false) = none ∧ report disputed 4 (person false) = some 150 ∧
    report disputed 2 (person true) = some 150 := by decide

theorem no_common_history (ctx : Context (person false)) :
    ¬ ∃ os : Nat → Outcome, ∀ k, Witness recipient (view ctx disputed k) (os k) ∧
      Witness recipient (view ctx (broad disputed) k) (os k) := by
  rw [all_days]
  exact fun h => h rfl

theorem forged :
    report (splitRoute .unauthorized) 2 (person false) = some 0 ∧
    report (splitRoute .unauthorized) 3 (person false) = some 50 ∧
    report (splitRoute .unauthorized) 4 (person false) = some 150 ∧
    report (splitRoute .authorized) 4 (person false) = some 150 := by decide

theorem books :
    let ctx : Context (person false) := ⟨opening,some 1,true⟩
    let row := fun k => result ctx (splitRoute .unauthorized) k
    (row 1).waiting = true ∧ (row 2).waiting = false ∧
    (row 3).designated.principal = (row 2).designated.principal ∧
    (row 4).designated.principal + 100 = (row 2).designated.principal ∧
    (row 4).otherDebt = (row 1).otherDebt := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookReceipt
