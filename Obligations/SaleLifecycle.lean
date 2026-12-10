import Obligations.Sale
import Obligations.ProperPerformance
import Obligations.PerformanceInKind

/-! Сквозной пример по Сарбашу, с. 13, 32–38. Содержание требования, проверка
срока и судебная защита относятся к одной обязанности передать вещь. -/

namespace Obligations.Sale

open PerformanceInKind ProperPerformance

variable {Party Item : Type} (s : Sale Party Item)

def deliveryCase (due asOf : Nat) (history : PerformanceHistory)
    (facts : SeveralDebtors.ClaimFacts) (exceptions : ExceptionSource → Prop) (request : Prop) :
    PerformanceInKind.Case Party (SaleAct Item) where
  obligation := ⟨s.delivery, due, history⟩
  asOf := asOf
  claimFacts := facts
  excludesCoercion := exceptions
  penaltyRequestedByCreditor := request

/-- Сначала срок уже истёк, а вещь ещё не передана. Затем покупатель принял
именно эту вещь с опозданием. История продажи одна. Меняется дата её оценки. -/
theorem deliveryBeforeAndAfter (due judgment delivered : Nat)
    (dueByJudgment : due ≤ judgment) (late : judgment < delivered)
    (facts : SeveralDebtors.ClaimFacts) (passes : facts.PassesTwoChecks)
    (exceptions : ExceptionSource → Prop) (clear : ¬ ∃ reason, exceptions reason) (request : Prop) :
    let history := PerformanceHistory.fulfilled ⟨delivered, true⟩
    let c := s.deliveryCase due judgment history facts exceptions request
    c.MayDemandInKind s.buyer s.seller (.perform (.transferOwnership s.item)) ∧
      c.BasisForOrder ∧
      ¬ (s.deliveryCase due delivered history facts exceptions request).MayDemandInKind
          s.buyer s.seller (.perform (.transferOwnership s.item)) ∧
      ¬ Timely c.obligation := by
  have outstanding : due ≤ judgment ∧ judgment < delivered := ⟨dueByJudgment, late⟩
  exact ⟨⟨⟨rfl, rfl, rfl⟩, outstanding, clear⟩, ⟨⟨outstanding, clear⟩, passes⟩,
    fun second => Nat.lt_irrefl delivered second.2.1.2,
    acceptingLateGoodsDoesNotCureDelay due delivered (Nat.lt_of_le_of_lt dueByJudgment late)⟩

/-- Исполнимый пример с конкретным судебным актом. Те же факты о передаче
вещи определяют принадлежность требования, просрочку и сумму начисления. -/
example :
    let sale : Sale String Nat := ⟨"продавец", "покупатель", 17, 120⟩
    let facts : SeveralDebtors.ClaimFacts := ⟨True, False, False⟩
    let history := PerformanceHistory.fulfilled ⟨15, true⟩
    let c := sale.deliveryCase 8 10 history facts (fun _ => False) True
    ∃ basis : c.BasisForOrder,
      let award := CourtRecord.periodicAward basis trivial 12 (by decide) 100 (by decide)
      c.MayDemandInKind "покупатель" "продавец" (.perform (.transferOwnership 17)) ∧
        ¬ (sale.deliveryCase 8 15 history facts (fun _ => False) True).MayDemandInKind
            "покупатель" "продавец" (.perform (.transferOwnership 17)) ∧
        ¬ Timely c.obligation ∧ award.accrued 11 = 0 ∧ award.accrued 14 = 200 ∧
          award.accrued 15 = 300 ∧ award.accrued 25 = 300 := by
  let sale : Sale String Nat := ⟨"продавец", "покупатель", 17, 120⟩
  have chain := sale.deliveryBeforeAndAfter 8 10 15 (by decide) (by decide)
    ⟨True, False, False⟩ ⟨trivial, fun h => h.1⟩ (fun _ => False) (fun ⟨_, h⟩ => h) True
  exact ⟨chain.2.1, chain.1, chain.2.2.1, chain.2.2.2, rfl, rfl, rfl, rfl⟩

end Obligations.Sale
