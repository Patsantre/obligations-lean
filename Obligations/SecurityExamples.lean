import Obligations.Penalty

namespace Obligations.SecurityExamples
open Security Penalty PerformanceTerm

def loan : Installments Nat String :=
  ⟨17, "заёмщик", "заимодавец", 1, 600000, [⟨10, 300000⟩, ⟨20, 300000⟩], by decide,
    [⟨14, 150000⟩, ⟨24, 450000⟩]⟩
private def restitution : LoanStatus := .invalid (.fixed ⟨18,18,by decide⟩)
private def surety : Instrument Nat := ⟨17, .surety, true, some 400000, false, true⟩

-- До наступления срока возврата имущество уже получено и его возврат
-- обеспечен. Реституционное требование имеет свой срок и одну историю возвратов.
example :
    (loanPosition loan .binding {} 12).due = 300000 ∧
    (loanPosition loan restitution {} 12).claim id = none ∧
    surety.backing (loanPosition loan restitution {} 12) = .accessory .restitution 400000 ∧
    (loanPosition loan restitution {} 19).claim id =
      some ⟨"заёмщик", "заимодавец", .perform 450000⟩ ∧
    surety.backing (loanPosition loan restitution {} 19) = .accessory .restitution 400000 ∧
    surety.backing (loanPosition loan restitution {} 24) = .absent ∧
    (loanPosition loan restitution {} 24).claim id = none := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Недействительная ипотека и действительная основная обязанность. Для
-- сравнения берём дело, где нотариальная форма требуется, и дело, где
-- простой письменной формы достаточно. Прочие требования соблюдены.
example :
    let p := loanPosition loan .binding {} 12
    let bad : Instrument Nat := ⟨17, .pledge, mortgageForm true true false, none, false, true⟩
    let good := {bad with effective := mortgageForm true false false}
    p.claim id = some ⟨"заёмщик", "заимодавец", .perform 300000⟩ ∧
    bad.backing p = .absent ∧ good.backing p = .accessory .contract 600000 ∧
    good.allocationStatus p = some .securedOtherwise ∧
    ({good with securedId := 18}).backing p = .absent ∧
    ({good with method := .independentGuarantee}).backing (loanPosition loan .binding {} 24) =
      .independentTerms := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private def sale : Sale String String := ⟨"продавец", "покупатель", "машина", 90000⟩
private def installments := Installments.ofSale sale 5 1
  [⟨10,30000⟩,⟨20,30000⟩,⟨30,30000⟩] [⟨10,30000⟩,⟨20,30000⟩,⟨30,30000⟩] (by decide)
example :
    let s : Instrument Nat := ⟨5, .surety, true, none, false, true⟩
    s.backing (installments.position 9) = .accessory .contract 90000 ∧
    s.backing (installments.position 20) = .accessory .contract 30000 ∧
    (installments.position 20).claim (SaleAct.pay (Item := String)) = none ∧
    s.backing (installments.position 30) = .absent := ⟨rfl,rfl,rfl,rfl⟩

-- Одна и та же недействительная сделка: обычная договорная пеня и оговорка
-- на случай просрочки реституции дают разные ответы (п. 64 Пленума № 7).
private def ordinary : Clause Nat := ⟨17,.signedDocument,true,true,true,false,{dailyBps := 100}⟩
private def returnPenalty := {ordinary with forRestitution := true}
private def lateReturn := loanDelay loan restitution {} (fun _ => .liable)

-- Правило ст. 319.1 из главы 2 получает фактическую обеспеченность двух
-- однородных денежных долгов. Оба подлежат исполнению в один день.
private def allocation (mortgageValid : Bool) := do
  let first := loanPosition loan .binding {} 12
  let second := {first with id := 18}
  let mortgage : Instrument Nat := {securedId := 18, method := .pledge, effective := mortgageValid}
  let penaltyOnly ← ordinary.instrument.allocationStatus first
  let pledge ← mortgage.allocationStatus second
  return PaymentAllocation.datedOrder 10 10 penaltyOnly pledge 12 .absent

example : allocation true = some (.firstThen .first) ∧ allocation false = some .proportional :=
  ⟨rfl,rfl⟩

example :
    lateReturn.accrued none (some ordinary) ⟨18,none⟩ 24 = .ok none ∧
    lateReturn.accrued none (some returnPenalty) ⟨18,none⟩ 18 = .ok (some ⟨.contract,0⟩) ∧
    lateReturn.accrued none (some returnPenalty) ⟨18,none⟩ 24 = .ok (some ⟨.contract,27000⟩) ∧
    lateReturn.accrued none (some {returnPenalty with otherwiseValid := false}) ⟨18,none⟩ 24 =
      .ok none := ⟨rfl,rfl,rfl,rfl⟩

def repair : RepairNovation String String :=
  ⟨"арендатор","арендодатель","ремонт помещения",80000,50000,10,true⟩
example :
    (repair.accounts 9 .pending).rentClaim = some ⟨"арендатор","арендодатель",.perform 80000⟩ ∧
    (repair.accounts 10 .pending).rentClaim = none ∧
    (repair.accounts 10 .pending).repairDuty =
      some ⟨"арендатор","арендодатель",.perform "ремонт помещения"⟩ ∧
    (repair.accounts 10 .pending).held = 50000 ∧
    (repair.accounts 18 (.ongoingWithLoss 30000)).held = 20000 ∧
    (repair.accounts 20 (.endedWithLoss 65000)).lossClaim =
      some ⟨"арендатор","арендодатель",.perform 15000⟩ ∧
    (repair.accounts 20 (.endedWithLoss 30000)).refundable = 20000 ∧
    (repair.accounts 20 .accepted).refundable = 50000 ∧
    (({repair with carryDeposit := false}).accounts 10 .pending).refundable = 50000 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Obligations.SecurityExamples
