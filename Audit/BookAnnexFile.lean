import Audit.BookExpenseLinkHistory
namespace Obligations.Audit.BookAnnex
open IndependentGuarantee IndependentGuarantee.BeneficiaryLiability IndependentGuarantee.Variation
open BookBankGap (actual)
open BookBeneficiary (Point)
open BookUnified (burden ledger105)
open BookExpenseLink (recourse evidence split allocated amounts)
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

def original := BookBank.raw ledger105
def packet := {original with main := {original.main with
  annexes := [⟨"расчёт",.original,some true,[]⟩]}}
def file := {BookBank.file ledger105 true with
  caseData := {BookBank.book ledger105 true with filings := some [packet]}}
def doc := Basis.unreliableAnnex 0 0
inductive Ground where | demand | document | both deriving DecidableEq
def grounds : Ground → List Basis
  | .demand => [.unjustifiedDemand]
  | .document => [doc]
  | .both => [.unjustifiedDemand,doc]

def dossier (gs : List Basis) (s : Option Shares) (x y : Nat) (a b : Causation) :=
  {evidence s y b with
    findings := [⟨⟨16,1⟩,gs,some 400⟩],
    expenses := [("проверка",⟨.guarantor,⟨15,1⟩,x,a⟩),("кредит",⟨.principal,⟨15,1⟩,y,b⟩)]}

def compute (g : Ground) (s : Option Shares) (x y : Nat) (a b : Causation) :=
  (assess file recourse (dossier (grounds g) s x y a b) actual.cut).map
    fun z => (z.paymentLoss,z.bankCapitalCeiling,z.bankBalance,z.principalBalance)

theorem sameDemand : packet.demandAt (BookBank.sent ledger105) = BookBank.ask ledger105 := rfl
theorem missing :
    assess (BookBank.file ledger105 true) recourse (dossier [doc] none 0 0 .unrelated .unrelated)
      actual.cut = .error .conductUnproved := by rfl
theorem exampleDoc :
    compute .document (some ⟨15,35,0⟩) 3 7 (.attributable doc) (.attributable doc) =
      .ok (⟨15,35,0⟩,some 30,18,42) := by rfl

end Obligations.Audit.BookAnnex
