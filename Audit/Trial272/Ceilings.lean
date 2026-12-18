import Audit.Trial272.Kernel
import Audit.BookPointLossFault
import Audit.LiabilityCapConsistency
import Audit.Trial272.WorkLoss
import Obligations.LiabilityLimits

namespace Obligations.Audit.Trial272.Ceilings
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open Damages WorkLoss
def flag (n : Nat) : ClaimTransfer.Statutory.Evidence := .decided (on n) (atDay 5)
def article (u : LimitTerms Nat Nat) (expense : Nat) :=
  let f := lossBook [⟨7,atDay 4,proved,.actual (.established expense (atDay 5))⟩]
  {f with limitTerms := some u}
def review (u : LimitTerms Nat Nat) (expense : Nat) :=
  let status := match u.clauseStatus (atDay 6) (atDay 6) with
    | .applies => 1 | .noReduction => 2 | .void400 => 3 | .void401 => 4 | _ => 0
  match result (article u expense) (atDay 6) with
  | .ok z => one [status,z.actual,z.damages,bit z.damagesDuty.isSome]
  | _ => []

namespace P230
/- 5.9/1 · 283:30 · Obligations.Audit.LiabilityCapConsistency.amount_result
Ущерб по договору 1, эпизоду 3 и обязанности 2 возник 4. Кредитор 5, должник 4. Размер ущерба и размер оговорки не служат условием допуска решения. Срез 6. · Какой предел реально уменьшает выплату
Сарбаш о неполном возмещении. Предполагается применимость законодательной меры к конкретному эпизоду.
Договорный предел согласован до нарушения, иных препятствий нет. При установленном умысле договорный предел отпадает.
Поля фактов · lawN:предел по закону;termN:согласовано;costN:расход;intentN:умысел
Поля ведомости · stateN:1 действует 2 не снижает 3 защита 4 умысел;actualN:ущерб;due:присуждено;has:обязанность
При расходе 100 и пределах 80 и 60 остаётся 60, при умысле 80. На расходе 40 результат тот же при разном статусе оговорки.
Применимость самого законодательного предела здесь не оспаривается. -/
def docketKey : String := "Ущерб по договору 1, эпизоду 3 и обязанности 2 возник 4. Кредитор 5, должник 4. Размер ущерба и размер оговорки не служат условием допуска решения. Срез 6. · Какой предел реально уменьшает выплату"

def inputs : List Input :=
  [hearing docketKey [80,60,100,0] 6 6 0,
   hearing docketKey [80,80,100,0] 6 6 0,
   hearing docketKey [80,60,100,1] 6 6 0,
   hearing docketKey [50,60,100,0] 6 6 0,
   hearing docketKey [80,60,40,0] 6 6 0,
   hearing docketKey [80,60,40,1] 6 6 0,
   hearing docketKey [80,0,100,0] 6 6 0]

def actual (ev : Input) : Outcomes :=
  let lawN := ev.history.2.getD 0 0
  let termN := ev.history.2.getD 1 0
  let costN := ev.history.2.getD 2 0
  let intentN := ev.history.2.getD 3 0
  let c : CapClause Nat := ⟨6,atDay 1,termN,flag 0,flag 0,flag intentN,flag 0,none⟩
  review ⟨lossRef,some ⟨10,false,some lawN⟩,some c⟩ costN

def separate (ev : Input) : Outcomes :=
  let lawN := ev.history.2.getD 0 0
  let termN := ev.history.2.getD 1 0
  let costN := ev.history.2.getD 2 0
  let intentN := ev.history.2.getD 3 0
  let s := if lawN≤termN then 2 else if intentN==1 then 4 else 1
  let a := min costN (if s==1 then termN else lawN)
  one [s,costN,a,bit (a>0)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let lawN := ev.history.2.getD 0 0
  let termN := ev.history.2.getD 1 0
  match sheet with
  | [stateN,actualN,due,has] =>
    due≤lawN && due≤actualN && (due>0)==(has==1) && (stateN != 1 || due≤termN)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,100,60,1]],[[2,100,80,1]],[[4,100,80,1]],[[2,100,50,1]],[[1,40,40,1]],[[4,40,40,1]],[[1,100,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P230

namespace P231
/- 5.9/2 · 284:22 · Obligations.Damages.protectedAdvanceClause
Ущерб по договору 1, эпизоду 3 и обязанности 2 возник 4. Кредитор 5, должник 4. Размер ущерба и размер оговорки не служат условием допуска решения. Срез 6. · Защита при присоединении или статусе потребителя
Сарбаш. В модели достаточно одного из двух признаков при существовании специальной законной меры.
Ущерб 100, закон 80 при наличии специальной меры, договор 30. Умысел отсутствует. Вариант соглашения после нарушения оценивается только по исследуемому основанию.
Поля фактов · adh:присоединение;consumer:потребитель;statN:специальная мера;dayN:согласовано
Поля ведомости · stateN:1 применяется 3 заблокировано защитой;actualN:ущерб;due:возмещение;has:обязанность
Одного признака достаточно. На дате самого нарушения условие предварительности уже не выполняется при одинаковом моменте.
Не выводится действительность поздней оговорки по иным основаниям. -/
def docketKey : String := "Ущерб по договору 1, эпизоду 3 и обязанности 2 возник 4. Кредитор 5, должник 4. Размер ущерба и размер оговорки не служат условием допуска решения. Срез 6. · Защита при присоединении или статусе потребителя"

def inputs : List Input :=
  [hearing docketKey [1,0,1,1] 6 6 0,
   hearing docketKey [0,0,1,1] 6 6 0,
   hearing docketKey [1,1,1,1] 6 6 0,
   hearing docketKey [0,1,1,1] 6 6 0,
   hearing docketKey [1,0,0,1] 6 6 0,
   hearing docketKey [1,0,1,4] 6 6 0,
   hearing docketKey [1,0,1,5] 6 6 0]

def actual (ev : Input) : Outcomes :=
  let adh := ev.history.2.getD 0 0
  let consumer := ev.history.2.getD 1 0
  let statN := ev.history.2.getD 2 0
  let dayN := ev.history.2.getD 3 0
  let c : CapClause Nat := ⟨6,atDay dayN,30,flag adh,flag consumer,flag 0,flag 0,none⟩
  review ⟨lossRef,if on statN then some ⟨10,false,some 80⟩ else none,some c⟩ 100

def separate (ev : Input) : Outcomes :=
  let adh := ev.history.2.getD 0 0
  let consumer := ev.history.2.getD 1 0
  let statN := ev.history.2.getD 2 0
  let dayN := ev.history.2.getD 3 0
  if dayN<4 && statN==1 && adh+consumer>0 then one [3,100,80,1] else one [1,100,30,1]

def balance (ev : Input) (sheet : Record) : Bool :=
  let dayN := ev.history.2.getD 3 0
  match sheet with
  | [stateN,actualN,due,has] =>
    actualN==100 && due==30+50*bit (stateN==3) && has==1 && (stateN==1 || dayN<4)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[3,100,80,1]],[[1,100,30,1]],[[3,100,80,1]],[[3,100,80,1]],[[1,100,30,1]],[[1,100,30,1]],[[1,100,30,1]]] := by
  rw [trial.replay checked]
  rfl
end P231

end Obligations.Audit.Trial272.Ceilings
