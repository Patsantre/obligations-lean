import Audit.CreditMoneyDiagnostics
import Audit.CreditMoneyAllKeys
import Audit.CreditMoneyLinkedTests

namespace Obligations.Audit.CreditMoneyScanTests
open CreditMoneyCatalog CreditMoneyScan CreditMoneyComplete CreditMoneyVerdict
open CreditMoneyLinkedTests
open BatchCounterExample (loan rent)
open BatchCounterCreditMix (final connected)
open BatchCounterLater (vs v)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def morning := raw CreditMoneyLinkedTests.start
def noon := raw CreditMoneyLinkedTests.payment
def endDay := raw CreditMoneyLinkedTests.finish

theorem catalog : keys [morning,noon,endDay] = [loan.target,rent.target] := by rfl

theorem allPass : validate .designated morning [noon,endDay] = none ∧
    validate .whole morning [noon,endDay] = none := ⟨rfl,rfl⟩

def late : Slice String := ⟨final,⟨8,0⟩,[v],(connected 8).1⟩

theorem hidden :
    missing late loan.target = none ∧
    scan [late,noon] = some ⟨⟨8,0⟩,rent.target,.failure (.factNeeded "зачёт/2/2з/0")⟩ :=
  ⟨rfl,rfl⟩

def fromBook (b : Discharge.Book String String) : Slice String :=
  ⟨b,⟨9,0⟩,[],BatchCounterCredit.accounting _ _ [] (by intro k d c _ _ p m; contradiction)⟩

def orphan := fromBook {final with duties := final.duties.take 1}
def twice := fromBook {final with duties := final.duties ++ final.duties.take 1}

theorem invalid : scan [orphan] = some ⟨⟨9,0⟩,rent.target,.absent⟩ ∧
    scan [twice] = some ⟨⟨9,0⟩,loan.target,.duplicate⟩ := ⟨rfl,rfl⟩

theorem gap : missing (fromBook (CreditOperationTests.ledger [CreditOperationTests.pending]
    [CreditOperationTests.receipt])) loan.target = some ⟨⟨9,0⟩,loan.target,.unlinked⟩ := by rfl

def unopened : Slice String := ⟨final,⟨1,0⟩,[],(connected 1).1⟩

theorem twoFaults : CreditMoneyDiagnostics.faults [unopened] =
    [⟨⟨1,0⟩,rent.target,.outside⟩,⟨⟨1,0⟩,loan.target,.outside⟩] := by rfl

end Obligations.Audit.CreditMoneyScanTests
