import Audit.BookPromiseTable
namespace Obligations.Audit.BookPromise
open IndependentGuarantee
variable {K P : Type}

def missing : Feed String := fun _ _ => none
def source : Quantity String := .observed "поставка"

theorem cancellation :
    (Quantity.subtract source source).eval missing 14 = none ∧
    certain missing (.subtract source source) 14 0 = true ∧
    certain missing (.atMost 0 source) 14 0 = true := by decide

theorem gaps :
    solutions missing [⟨.add source source,3,7⟩] = [] ∧
    solutions missing [⟨.add source source,3,8⟩] = [4] ∧
    solutions missing [⟨.subtract (.fixed 8) source,3,6⟩,⟨source,4,3⟩] = [] := by decide

theorem saturated (x : Nat) :
    fits missing [⟨.atMost 4 source,3,4⟩] x ↔ 4 ≤ x := by
  simp [fits,Quantity.eval,source,fill,missing]; omega

theorem two_days :
    solutions missing [⟨.fromDay 5 (.fixed 9) source,4,9⟩,⟨.fromDay 5 (.fixed 9) source,5,6⟩] =
      [6] := by decide

def promise : Terms String String := BookBank.terms (BookCashBankTests.L BookCashBankTests.over)

def call (asset : Subject String) : Demand String String :=
  ⟨"вызов","г","фонд","банк",asset,"неплатёж",500,15⟩

def assess (asset : Subject String) (ack : Bool) :=
  ({promise with subject := asset} : Terms String String).claim
    {sentOn := some 12, ordinaryNoncashRules := ack} (call asset) 16

theorem goods :
    assess (.money "RUB") false = .ok (some ⟨"банк","фонд",.perform ⟨.money "RUB",400⟩⟩) ∧
    assess (.genericGoods "зерно") false = .error .performanceNeedsAdaptation ∧
    assess (.shares "А") true = .ok (some ⟨"банк","фонд",.perform ⟨.shares "А",400⟩⟩) ∧
    assess (.bonds "Б") true = .ok (some ⟨"банк","фонд",.perform ⟨.bonds "Б",400⟩⟩) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem same_answer (x : Nat) :
    fits missing (readings ⟨.add source source,missing,[]⟩) x ↔ x = 200 := by
  simp [fits,readings,Quantity.eval,fill,source,missing]; omega

end Obligations.Audit.BookPromise
