import Obligations.PerformanceAtDebtorExpense
import Obligations.CoverDamageExamples

namespace Obligations.Audit.SystematicLiability

open Damages Damages.AtDebtorExpense
open Surety (Moment)

private def day (n : Nat) : Moment := ⟨n, 12⟩
private def yes (n : Nat) := ClaimTransfer.Statutory.Evidence.decided true (day n)
private def ref := CoverDamageExamples.endWork.ref
private def construction := ContractTransferExamples.construction

private def file : File String String :=
  { ref, market := {place := "Тула", currency := "рубль"},
    completeThrough := day 30, heads := [] }

private def reduction (head : String) : CreditorConduct.Review String String :=
  { ref, id := "решение", currency := "рубль", target := .head head,
    throughTime := day 23, evidenceClosed := some (day 23),
    reasons := [.increasedLoss (yes 23) (yes 23)], order := some ⟨100, 80, day 23⟩ }

private def repair : Job String String :=
  { ref, id := "ремонт", orderedBy := ref.creditor, route := .own,
    item := "секция", units := 1, ordered := day 22, known := day 22, timely := yes 22 }

private def expense (id : String) (n date : Nat) : Cost String String :=
  ⟨ref, id, repair.id, ref.creditor, "рубль", .ownResources, n,
   day date, day date, true, yes date⟩

private def book : Book String String :=
  { rules := ⟨.work, none, none⟩, completeThrough := day 30, jobs := [repair],
    costs := [expense "материал" 100 23, expense "труд" 50 25] }

private def repairClaim (cut : Nat) (f : File String String) (journal := book) :=
  (workClaim construction f ⟨ref.contract, ref.duty, "цена", 10, 1000, 0⟩
    "замена" id journal (day cut) (day 28) (fun _ => .liable) Prod.mk).map (fun p => p.2.damages)

private def lossHead (id : String) (n date : Nat) : Head String :=
  ⟨id, day date, yes date, .actual (.established n (day date))⟩

def itemizedClaim (cut : Nat) :=
  let f := {file with
    heads := [lossHead "материал" 100 23, lossHead "труд" 50 25],
    creditorConduct := [reduction "материал"]}
  (workAward construction f (day cut) (day 28) (fun _ => .liable) Prod.mk).map (·.damages)

def reviewedRepair (cut : Nat) := repairClaim cut {file with creditorConduct := [reduction "замена"]}

def repairWithOrder (base retained later : Nat) (first := 100) :=
  let review := {reduction "замена" with order := some ⟨base, retained, day 23⟩}
  repairClaim 25 {file with creditorConduct := [review]}
    {book with costs := [expense "материал" first 23, expense "труд" later 25]}

/-- Суд учёл первые 100 расходов и оставил 80. Затем возник новый расход в 50.
Проверены обычный и специальный способы представить эти расходы. -/
theorem laterRepairExpenseAfterPartialJudgment :
    repairClaim 25 file = .ok 150 ∧
    repairClaim 23 {file with creditorConduct := [reduction "замена"]} = .ok 80 ∧
    itemizedClaim 23 = .ok 80 ∧ itemizedClaim 25 = .ok 130 := by
  repeat' first | apply And.intro | rfl

end Obligations.Audit.SystematicLiability

