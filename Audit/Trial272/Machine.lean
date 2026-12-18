import Audit.Trial272.Kernel
import Obligations.PerformanceAfterLiability
import Obligations.PerformanceAfterLiabilityExamples

namespace Obligations.Audit.Trial272.Machine
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open Damages Damages.PerformanceAfterLiability
open Surety (Moment)
def d (day : Nat) : Moment := ⟨day,24⟩
def yes (day : Nat) := ClaimTransfer.Statutory.Evidence.decided true (d day)
def sale : Sale String String := ⟨"продавец","покупатель","станок",1000⟩
def delivery := "передача станка"
def target : Target String := ⟨"продажа",delivery⟩
def court (day : Nat) :=
  sale.deliveryCase 10 day .pending ⟨True,False,False⟩ (fun _ => False) False
def saleCase (failure : Failure) (subject : String) : Matter String String (SaleAct String) :=
  let r : Ref String String := ⟨target.contract,subject,"нарушение договора",sale.seller,sale.buyer,d 11⟩
  let incident : Penalty.Incident String String :=
    ⟨subject,sale.seller,sale.buyer,.contract,(fun day => if day == 11 then some 1000 else none),fun _ => .liable⟩
  {contract := target.contract,principalDuty := delivery,performance := court 20,breach := ⟨r,.liable⟩,failure,
   understood := yes 11,coversPerformance := yes 15,
   file := {
     ref := r,market := {place := "Москва",currency := "рубль"},completeThrough := d 31,
     heads := [⟨"потери",d 12,yes 12,.actual (.established 500 (d 12))⟩]},
   sanction := {ref := r,currency := "рубль",incident,throughDay := 11,clause := some {
     debtId := subject,form := .signedDocument,agreedForThisBreach := true,tariff := {fine := 100}}}}
def receipt (m : Matter String String α) (c : Credit String) (key : String) (day n : Nat) :
    Receipt String String := ⟨m.file.ref,key,m.file.market.currency,d day,d day,c,n⟩
def payments (m : Matter String String α) (fine loss : Nat) :=
  {m with file := {m.file with receipts := [receipt m .paidPenalty "штраф" 15 fine,
     receipt m .paidDamages "убытки" 18 loss]}}

def remaining (m : Matter String String (SaleAct String)) (day : Nat) :=
  let x := {m with performance := {m.performance with asOf := day}}
  match x.compensationBalances x.file (d day) (d 30),x.status (d day) (d 30) with
  | .ok (.payable (.ok p) (.ok l)),.ok status =>
    one [p,l,bit (status == Status.retained),bit (status == Status.released .compensation)]
  | .ok (.payable (.ok p) (.ok l)),.error .coverage => one [p,l,0,2]
  | _,_ => []

namespace P221
/- 5.5/1 · 273:17 · Obligations.Damages.PerformanceAfterLiability.Matter.improper_keeps
Факты поставки станка ценой 1000 по примеру PerformanceAfterLiabilityExamples. Срок 10, нарушение 11, ущерб 500, штраф 100, платёж штрафа 15 и возмещения 18. Состояние обязанности и возможность иска различаются. · Ненадлежащее исполнение после расчёта
Сарбаш о сохранении исполнения в натуре при ненадлежащем предоставлении.
Передача подлежит исполнению. Дефект исполнения и полное неисполнение относятся к одной и той же обязанности передать станок. Специальная оговорка при наличии относится именно к передаче станка.
Поля фактов · defect:ненадлежащее предоставление;clauseN:оговорка о замене;lossPaid:уплата возмещения
Поля ведомости · pen:штраф;money:убытки;kept:сохранена передача;closeN:замена расчётом
При полном расчёте за ненадлежащее исполнение обязанность передать станок сохраняется. Специальная оговорка меняет этот результат после полного расчёта.
Проверяется основание освобождения от той же основной обязанности. Возмещение не доказывает фактическую передачу. -/
def docketKey : String := "Факты поставки станка ценой 1000 по примеру PerformanceAfterLiabilityExamples. Срок 10, нарушение 11, ущерб 500, штраф 100, платёж штрафа 15 и возмещения 18. Состояние обязанности и возможность иска различаются. · Ненадлежащее исполнение после расчёта"

def inputs : List Input :=
  [hearing docketKey [1,0,400] 20 30 0,
   hearing docketKey [0,0,400] 20 30 0,
   hearing docketKey [1,1,400] 20 30 0,
   hearing docketKey [1,1,399] 20 30 0,
   hearing docketKey [1,0,399] 20 30 0,
   hearing docketKey [1,0,0] 20 30 0]

def actual (ev : Input) : Outcomes :=
  let defect := ev.history.2.getD 0 0
  let clauseN := ev.history.2.getD 1 0
  let lossPaid := ev.history.2.getD 2 0
  let m := saleCase (if on defect then .improper else .total) delivery
  let s : Special String := ⟨target,.agreement "замена",.release,yes 10⟩
  remaining (payments {m with special := if on clauseN then some s else none} 100 lossPaid) 20

def separate (ev : Input) : Outcomes :=
  let defect := ev.history.2.getD 0 0
  let clauseN := ev.history.2.getD 1 0
  let lossPaid := ev.history.2.getD 2 0
  let close := bit (lossPaid≥400 && (defect==0 || clauseN==1))
  one [0,400-lossPaid,1-close,close]

def balance (ev : Input) (sheet : Record) : Bool :=
  let lossPaid := ev.history.2.getD 2 0
  match sheet with
  | [pen,money,kept,closeN] =>
    pen+money==400-lossPaid && kept+closeN==1 && (closeN==0 || money==0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,0,1,0]],[[0,0,0,1]],[[0,0,0,1]],[[0,1,1,0]],[[0,1,1,0]],[[0,400,1,0]]] := by
  rw [trial.replay checked]
  rfl
end P221

namespace P222
/- 5.5/2 · 273:39 · Obligations.Damages.PerformanceAfterLiability.Matter.total_satisfied
Факты поставки станка ценой 1000 по примеру PerformanceAfterLiabilityExamples. Срок 10, нарушение 11, ущерб 500, штраф 100, платёж штрафа 15 и возмещения 18. Состояние обязанности и возможность иска различаются. · Полное неисполнение и покрытие компенсации
Сарбаш о замене исполнения деньгами. Погашение обеих частей рассчитывается по выписке.
Не исполнена сама передача. Отдельная оценка полноты состава убытков, 2 означает неизвестность. Никаких самостоятельных способов прекращения не задано.
Поля фактов · paidP:за штраф;paidD:за убытки;scopeN:охвачен весь состав;cut:срез
Поля ведомости · pen:штраф;money:убытки;kept:сохранена;closeN:1 прекращена 2 пробел
Одной недоплаченной единицы достаточно для сохранения передачи. Переплата по другой части может её погасить. Нулевые остатки не устраняют неопределённость покрытия.
Полнота состава потерь самостоятельна, не вводится как итог освобождения. -/
def docketKey : String := "Факты поставки станка ценой 1000 по примеру PerformanceAfterLiabilityExamples. Срок 10, нарушение 11, ущерб 500, штраф 100, платёж штрафа 15 и возмещения 18. Состояние обязанности и возможность иска различаются. · Полное неисполнение и покрытие компенсации"

def inputs : List Input :=
  [hearing docketKey [100,400,1] 18 30 0,
   hearing docketKey [100,399,1] 18 30 0,
   hearing docketKey [99,400,1] 18 30 0,
   hearing docketKey [101,399,1] 18 30 0,
   hearing docketKey [99,401,1] 18 30 0,
   hearing docketKey [100,400,0] 18 30 0,
   hearing docketKey [100,400,2] 18 30 0,
   hearing docketKey [100,400,1] 17 30 0]

def actual (ev : Input) : Outcomes :=
  let paidP := ev.history.2.getD 0 0
  let paidD := ev.history.2.getD 1 0
  let scopeN := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let m := payments (saleCase .total delivery) paidP paidD
  let proof := if scopeN==2 then ClaimTransfer.Statutory.Evidence.pending else .decided (on scopeN) (d 15)
  remaining {m with coversPerformance := proof} cut

def separate (ev : Input) : Outcomes :=
  let paidP := ev.history.2.getD 0 0
  let paidD := ev.history.2.getD 1 0
  let scopeN := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let net := 500-(paidP+if cut≥18 then paidD else 0)
  let p := min net (100-paidP)
  let state := if net>0 then 0 else scopeN
  one [p,net-p,bit (state==0),state]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [pen,money,kept,closeN] =>
    pen≤100 && money≤400 && (kept==1)==(closeN==0) && (closeN==0 || pen+money==0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,0,0,1]],[[0,1,1,0]],[[1,0,1,0]],[[0,0,0,1]],[[0,0,0,1]],[[0,0,1,0]],[[0,0,0,2]],[[0,400,1,0]]] := by
  rw [trial.replay checked]
  rfl
end P222

namespace P223
/- 5.5/3 · 274:22 · Obligations.Damages.PerformanceAfterLiability.releaseEndsOriginalClaim
Факты поставки станка ценой 1000 по примеру PerformanceAfterLiabilityExamples. Срок 10, нарушение 11, ущерб 500, штраф 100, платёж штрафа 15 и возмещения 18. Состояние обязанности и возможность иска различаются. · Возможность требовать передачи после отказа
Сарбаш об отказе вследствие просрочки. Связь с условиями исполнения в натуре из главы 1.
Уведомление 17 с доказанной доставкой. Возможное фактическое исполнение 14. Иск покупателя к продавцу об этом станке, запретов понуждения нет.
Поля фактов · own:от покупателя;lost:утрачен интерес из-за просрочки;already:передано 14;cut:срез
Поля ведомости · retained:нет освобождения;releaseN:отказ сработал;suit:можно требовать передачу
После отказа иск об исходной передаче исключён. При состоявшейся передаче без освобождения иск также исключён, но по другому основанию.
Срок наступил и лица определены. Дата 14 строго предшествует отказу. Спор о событиях внутри одного дня не решён. -/
def docketKey : String := "Факты поставки станка ценой 1000 по примеру PerformanceAfterLiabilityExamples. Срок 10, нарушение 11, ущерб 500, штраф 100, платёж штрафа 15 и возмещения 18. Состояние обязанности и возможность иска различаются. · Возможность требовать передачи после отказа"

def inputs : List Input :=
  [hearing docketKey [1,1,0] 17 30 0,
   hearing docketKey [1,1,0] 16 30 0,
   hearing docketKey [0,1,0] 17 30 0,
   hearing docketKey [1,0,0] 17 30 0,
   hearing docketKey [1,1,1] 17 30 0,
   hearing docketKey [1,1,0] 20 30 0,
   hearing docketKey [1,0,1] 17 30 0]

def actual (ev : Input) : Outcomes :=
  let own := ev.history.2.getD 0 0
  let lost := ev.history.2.getD 1 0
  let already := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let r : Refusal String String := ⟨target,if on own then sale.buyer else sale.seller,sale.seller,d 17,yes 17,.decided (on lost) (d 16)⟩
  let h := if on already then PerformanceHistory.fulfilled ⟨14,true⟩ else .pending
  let c := sale.deliveryCase 10 cut h ⟨True,False,False⟩ (fun _ => False) False
  let m := {saleCase .improper delivery with performance := c,refusal := some r}
  let pending := match c.obligation.history with | .pending => true | .fulfilled p => decide (cut<p.day)
  match m.status (d cut) (d 30) with
  | .ok s => one [bit (s==.retained),bit (s==.released .refusal),bit (s==.retained && decide (c.obligation.dueDay≤cut) && pending)]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let own := ev.history.2.getD 0 0
  let lost := ev.history.2.getD 1 0
  let already := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let k := own*lost*(1-already)*bit (cut≥17)
  one [1-k,k,1-already-k]

def balance (ev : Input) (sheet : Record) : Bool :=
  let already := ev.history.2.getD 2 0
  match sheet with
  | [retained,releaseN,suit] =>
    retained+releaseN==1 && suit+already==retained
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,1,0]],[[1,0,1]],[[1,0,1]],[[1,0,1]],[[1,0,0]],[[0,1,0]],[[1,0,0]]] := by
  rw [trial.replay checked]
  rfl

theorem barred (why : Reason) (c : PerformanceInKind.Case String (SaleAct String)) :
    ¬ (Status.released why).MayDemand c sale.buyer sale.seller (.perform (.transferOwnership sale.item)) :=
  releaseEndsOriginalClaim why c _ _ _
theorem pendingAllows : (saleCase .improper delivery).MayDemand (d 20) (d 30)
    sale.buyer sale.seller (.perform (.transferOwnership sale.item)) := by
  refine ⟨.retained,rfl,rfl,⟨rfl,rfl,rfl⟩,⟨by decide,True.intro⟩,?_⟩
  rintro ⟨_,h⟩
  exact h
end P223

end Obligations.Audit.Trial272.Machine
