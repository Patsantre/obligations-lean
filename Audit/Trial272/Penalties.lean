import Audit.Trial272.Kernel
import Audit.BookForfeitCases
import Audit.BookForfeitForm
import Audit.BookForfeitLaw
import Audit.BookForfeitTariff
import Audit.BookForfeitTests

namespace Obligations.Audit.Trial272.Penalties
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open Penalty BookForfeit
def chooseRate {K : Type} [DecidableEq K] (id : K) (law : Option Statutory) (c : Clause K) (b : Nat) : Outcomes :=
  match Penalty.select id .contract law (some c) with
  | .ok (some x) =>
    let tag := match x.origin with | .contract => 1 | .statute => 2 | .increasedStatute => 3
    one [tag,x.tariff.dailyBps,x.tariff.scaledAt b]
  | .ok none => one [0,0,0]
  | .error .incomparableTariffs => one [4,0,0]
  | _ => []

namespace P087
/- 3.2/1 · 125:16 · Obligations.Audit.BookForfeit.capped
Предел единой санкции за просрочку цены 7
Сарбаш, сочетание штрафа и пени. Линейный тариф с потолком — реконструкция.
Должник 10, кредитор 20. Факт нарушения установлен. Штраф 5 и 100 базисных пунктов в день. База означает сумму дневных остатков. Сумма в единицах 1/10000 до округления.
Поля фактов · base:дневные остатки в сумме;cap:потолок
Поля ведомости · amount:начислено;excess:не начислено сверх лимита;last:граница
На пороге база 1500 даёт ровно 20. Следующая единица не меняет начисление, но увеличивает отсечённую часть. Предел ниже штрафа действует и на штраф.
Фактическая продолжительность просрочки и ставка за каждый день даны. Независимое взыскание иных санкций не исследуется. -/
def docketKey : String := "Предел единой санкции за просрочку цены 7"

def inputs : List Input :=
  [hearing docketKey [1500,20] 20 20 0,
   hearing docketKey [1501,20] 20 20 0,
   hearing docketKey [1499,20] 20 20 0,
   hearing docketKey [2000,20] 20 20 0,
   hearing docketKey [1500,21] 20 20 0,
   hearing docketKey [1500,4] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let base := ev.history.2.getD 0 0
  let cap := ev.history.2.getD 1 0
  let a := Tariff.mk 5 100 (some cap)
  let n := a.scaledAt base
  one [n,BookForfeit.line a base-n,cutoff a cap]

def separate (ev : Input) : Outcomes :=
  let base := ev.history.2.getD 0 0
  let cap := ev.history.2.getD 1 0
  let z := 500+base
  let u := cap*100
  one [100*min z u,100*(z-u),u-500]

def balance (ev : Input) (sheet : Record) : Bool :=
  let base := ev.history.2.getD 0 0
  let cap := ev.history.2.getD 1 0
  match sheet with
  | [amount,excess,_] =>
    amount+excess == 50000+100*base && amount ≤ cap*10000 && (excess==0 || amount==cap*10000)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[200000,0,1500]],[[200000,100,1500]],[[199900,0,1500]],[[200000,50000,1500]],[[200000,0,1600]],[[40000,160000,0]]] := by
  rw [trial.replay checked]
  rfl

theorem bounded (n : Nat) :
    (Tariff.mk 5 100 (some 20)).scaledAt n ≤ (Tariff.mk 5 100 none).scaledAt n :=
  capped ⟨5,100,some 20⟩ ⟨5,100,none⟩ 20 rfl (by decide) (by decide) (by decide) (by decide) n
end P087

namespace P088
/- 3.2/2 · 127:6 · Obligations.Audit.BookForfeit.excuses
Неустойка за задержку арендной платы 7
Сарбаш о связи ответственности с неустойкой. Условия ответственности из гл. 5.
Долг 1000 в каждый день начиная с первого. Письменная ставка 1 процент. Код 0 обычная ответственность, 1 предпринимательская. Причинная связь каждого освобождающего обстоятельства установлена.
Поля фактов · business:режим;noFault:нет вины;forceM:сила;prevent:помешал кредитор;cut:дней
Поля ведомости · liable:есть ответственность;penalty:неустойка;sum:с основным
При предпринимательской ответственности отсутствие вины само по себе сохраняет 30. Непреодолимая сила и препятствие кредитора убирают начисление, не основной долг.
Смешанные периоды с изменением ответственности по дням за пределами семейства. -/
def docketKey : String := "Неустойка за задержку арендной платы 7"

def inputs : List Input :=
  [hearing docketKey [0,1,0,0] 3 3 0,
   hearing docketKey [1,1,0,0] 3 3 0,
   hearing docketKey [1,1,1,0] 3 3 0,
   hearing docketKey [1,1,0,1] 3 3 0,
   hearing docketKey [0,0,0,0] 3 3 0,
   hearing docketKey [1,0,0,0] 3 3 0,
   hearing docketKey [1,0,1,0] 3 3 0,
   hearing docketKey [1,0,0,0] 2 3 0]

def actual (ev : Input) : Outcomes :=
  let business := ev.history.2.getD 0 0
  let noFault := ev.history.2.getD 1 0
  let forceM := ev.history.2.getD 2 0
  let prevent := ev.history.2.getD 3 0
  let cut := ev.cut.day
  let r := liability (if on business then .businessDefault else .fault) (on noFault) (on forceM) (on prevent)
  match (rent r).accrued none (some (term rate)) ⟨1,none⟩ cut with
  | .ok (some p) => one [bit (r == .liable),p.amount,1000+p.amount]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let business := ev.history.2.getD 0 0
  let noFault := ev.history.2.getD 1 0
  let forceM := ev.history.2.getD 2 0
  let prevent := ev.history.2.getD 3 0
  let cut := ev.cut.day
  if prevent+forceM+(1-business)*noFault>0 then one [0,0,1000] else one [1,10*cut,1000+10*cut]

def balance (ev : Input) (sheet : Record) : Bool :=
  let cut := ev.cut.day
  match sheet with
  | [liable,penalty,sum] =>
    penalty == 10*cut*liable && sum == 1000+penalty
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,0,1000]],[[1,30,1030]],[[0,0,1000]],[[0,0,1000]],[[1,30,1030]],[[1,30,1030]],[[0,0,1000]],[[1,20,1020]]] := by
  rw [trial.replay checked]
  rfl
end P088

namespace P089
/- 3.3/§ · 128:4 · Obligations.Audit.BookForfeit.form_iff
Письменная оговорка только для нарушения 4 по поставке
Сарбаш о форме соглашения о неустойке и его самостоятельности.
Договор поставки, событие 4 или 5. Должник согласен. Основная форма 0 устная, 1 нотариальная. Форма оговорки 0 устная, 1 документ, 2 письменный обмен. Законной неустойки нет. При допуске фиксированный штраф 5.
Поля фактов · form:форма оговорки;mainForm:основная;event:нарушение;consent:согласие кредитора;apart:отдельно
Поля ведомости · ok:применимо;amount:штраф;other:охват чужой аренды для этого события
Форма основного договора и размещение оговорки несущественны в допустимых сочетаниях. Устная форма оговорки, чужое нарушение либо отсутствие согласия исключают штраф.
Условия действительности основной сделки, помимо задаваемых фактов, не оспариваются. -/
def docketKey : String := "Письменная оговорка только для нарушения 4 по поставке"

def inputs : List Input :=
  [hearing docketKey [1,1,4,1,1] 20 20 0,
   hearing docketKey [0,1,4,1,1] 20 20 0,
   hearing docketKey [1,0,4,1,1] 20 20 0,
   hearing docketKey [2,1,4,1,1] 20 20 0,
   hearing docketKey [1,1,5,1,1] 20 20 0,
   hearing docketKey [1,1,4,0,1] 20 20 0,
   hearing docketKey [1,1,4,1,0] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let form := ev.history.2.getD 0 0
  let mainForm := ev.history.2.getD 1 0
  let event := ev.history.2.getD 2 0
  let consent := ev.history.2.getD 3 0
  let apart := ev.history.2.getD 4 0
  let a : BookForfeit.Agreement String := {proposal with mainForm := if on mainForm then .notarized else .oral, form := if form==0 then .oral else if form==1 then .document else .exchange, separate := on apart, creditorConsents := on consent}
  let c := clause a "поставка" event
  let ok := c.instrument.recognizes "поставка" .contract
  one [bit ok,if ok then c.tariff.fine else 0,bit (c.instrument.recognizes "аренда" .contract)]

def separate (ev : Input) : Outcomes :=
  let form := ev.history.2.getD 0 0
  let event := ev.history.2.getD 2 0
  let consent := ev.history.2.getD 3 0
  let v := consent*bit (form>0 && event==4)
  one [v,5*v,0]

def balance (ev : Input) (sheet : Record) : Bool :=
  let consent := ev.history.2.getD 3 0
  match sheet with
  | [ok,amount,other] =>
    other==0 && amount==5*ok && ok≤consent
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,5,0]],[[0,0,0]],[[1,5,0]],[[1,5,0]],[[0,0,0]],[[0,0,0]],[[1,5,0]]] := by
  rw [trial.replay checked]
  rfl
end P089

namespace P090
/- 3.4/1 · 129:27 · Obligations.Audit.BookForfeit.floor
Минимум по закону и пересечение двух тарифов
Сарбаш о законной неустойке. Сравнение на всех целых базах предусмотрено прежней моделью.
Долг 7, сумма дневных баз 1000. Закон 100 б.п. в день. При flat единичный штраф 5 замещает договорную пеню. Источник 2 закон, 3 повышение, 4 несопоставимость. Масштаб 1/10000.
Поля фактов · bps:ставка соглашения;allowed:повышение разрешено;flat:штраф вместо пени
Поля ведомости · src:источник;applied:ставка;amt:сумма
Снижение договором не вытесняет 100. Повышение до 200 работает лишь при разрешении. Фиксированные 5 больше при базе 100 и меньше при 1000, общего превосходства нет.
Пересекающиеся тарифы не разрешаются по одной наблюдаемой сумме. Код 4 означает открытый выбор. -/
def docketKey : String := "Минимум по закону и пересечение двух тарифов"

def inputs : List Input :=
  [hearing docketKey [50,1,0] 20 20 0,
   hearing docketKey [100,1,0] 20 20 0,
   hearing docketKey [200,1,0] 20 20 0,
   hearing docketKey [200,0,0] 20 20 0,
   hearing docketKey [50,1,1] 20 20 0,
   hearing docketKey [50,0,1] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let bps := ev.history.2.getD 0 0
  let allowed := ev.history.2.getD 1 0
  let flat := ev.history.2.getD 2 0
  let t := if on flat then Tariff.mk 5 0 none else ⟨0,bps,none⟩
  chooseRate 7 (some ⟨rate,on allowed⟩) (term t) 1000

def separate (ev : Input) : Outcomes :=
  let bps := ev.history.2.getD 0 0
  let allowed := ev.history.2.getD 1 0
  let flat := ev.history.2.getD 2 0
  if allowed==0 then one [2,100,100000] else if on flat then one [4,0,0]
  else if bps>100 then one [3,bps,bps*1000] else one [2,100,100000]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [src,applied,amt] =>
    (src==4 && amt==0) || (applied≥100 && amt==1000*applied)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[2,100,100000]],[[2,100,100000]],[[3,200,200000]],[[2,100,100000]],[[4,0,0]],[[2,100,100000]]] := by
  rw [trial.replay checked]
  rfl
end P090

namespace P091
/- 3.4/2 · 130:15 · Obligations.Audit.BookForfeit.raised_ok
Соглашение об увеличении до двух процентов по поставке
Сарбаш, специальный пример повышения законной неустойки.
По долгу «поставка» база одного дня 290. Должник согласен, закон допускает повышение. Письменное условие касается нарушения 4. Вычисление в 1/10000.
Поля фактов · consent:согласие кредитора;event:нарушение;written:письменно
Поля ведомости · origin:2 закон 3 повышение;bps:ставка;sum:сумма
При соглашении повышение удваивает неустойку. Без согласия, письменности или охвата именно события 4 сохраняется законная сумма 29000.
Спор о последующем снижении исследуется отдельно. -/
def docketKey : String := "Соглашение об увеличении до двух процентов по поставке"

def inputs : List Input :=
  [hearing docketKey [1,4,1] 20 20 0,
   hearing docketKey [0,4,1] 20 20 0,
   hearing docketKey [1,5,1] 20 20 0,
   hearing docketKey [1,4,0] 20 20 0,
   hearing docketKey [0,5,1] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let consent := ev.history.2.getD 0 0
  let event := ev.history.2.getD 1 0
  let written := ev.history.2.getD 2 0
  let a : BookForfeit.Agreement String := {raised.agreement with creditorConsents := on consent,form := if on written then .document else .oral}
  chooseRate "поставка" raised.law (clause a "поставка" event) 290

def separate (ev : Input) : Outcomes :=
  let consent := ev.history.2.getD 0 0
  let event := ev.history.2.getD 1 0
  let written := ev.history.2.getD 2 0
  let t := bit (event==4)*written*consent
  one [2+t,100*(1+t),29000*(1+t)]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [origin,bps,sum] =>
    sum==290*bps && bps==100*(origin-1)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[3,200,58000]],[[2,100,29000]],[[2,100,29000]],[[2,100,29000]],[[2,100,29000]]] := by
  rw [trial.replay checked]
  rfl

theorem oldFile : matchesClaim raised := raised_ok
end P091

end Obligations.Audit.Trial272.Penalties
