import Audit.Trial272.Kernel
import Audit.BookSiteInitial
import Audit.BookSiteMoves

namespace Obligations.Audit.Trial272.Location
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open PlaceOfPerformance
def obligation : Obligation Nat Nat := ⟨10,20,.perform 7⟩
def rooms (d c n : Nat) := if n == 10 then d else c
def assessHere (p attempt : Nat) : Record :=
  let tender : Tender Nat := ⟨8,attempt,false⟩
  let valid := (tender.assess p ⟨7,9,by decide⟩ (.ordinary none)).2
  [p,bit valid,bit (!valid)]

namespace P035
/- 2.10/1 · 69:12 · Obligations.Audit.BookSite.one_place
Должник 10, кредитор 20, предоставление 7. Номера мест положительны. Попытка в день 8 своевременна. Годность места отделена от факта получения · Согласование указаний на место для оплаты наличными
Сарбаш, конкуренция указаний фиксируется до выбора наиболее подходящего источника.
Адрес 10 равен 11, адрес 20 равен 21. Учитываются уже признанные применимыми указания закона и договора. Ноль означает отсутствие указания. При коллизии нули в первых двух графах означают отсутствие единого ответа.
Поля фактов · law:закон;clause:договор;attempt:предложено
Поля ведомости · place:место;proper:годное;clash:конфликт
Равные указания дают один ответ. Два несовместимых указания исключают его. При их отсутствии действует адрес кредитора.
Вход с двумя применимыми адресами требует разрешения приоритета. Последствия для просрочки до этого не фиксируются. -/
def docketKey : String := "Должник 10, кредитор 20, предоставление 7. Номера мест положительны. Попытка в день 8 своевременна. Годность места отделена от факта получения · Согласование указаний на место для оплаты наличными"

def inputs : List Input :=
  [hearing docketKey [31,31,31] 20 20 0,
   hearing docketKey [31,32,31] 20 20 0,
   hearing docketKey [0,31,31] 20 20 0,
   hearing docketKey [0,0,31] 20 20 0,
   hearing docketKey [0,0,21] 20 20 0,
   hearing docketKey [31,0,31] 20 20 0,
   hearing docketKey [31,31,32] 20 20 0,
   hearing docketKey [0,32,31] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let law := ev.history.2.getD 0 0
  let clause := ev.history.2.getD 1 0
  let attempt := ev.history.2.getD 2 0
  let atSource := fun u => initialPlace obligation (rooms 11 21) .cash (some u)
  let xs := [(Source.law,law),(.contract,clause)]
  let opts := ((xs.filter (fun q => q.2 > 0)).map atSource).eraseDups
  let v := opts.headD (initialPlace obligation (rooms 11 21) .cash)
  if opts.length > 1 then one [0,0,1] else one [v,bit (v == attempt),0]

def separate (ev : Input) : Outcomes :=
  let law := ev.history.2.getD 0 0
  let clause := ev.history.2.getD 1 0
  let attempt := ev.history.2.getD 2 0
  if law != clause && law*clause != 0 then one [0,0,1]
  else
    let n := if law+clause == 0 then 21 else max law clause
    one [n,bit (attempt==n),0]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [place,proper,clash] =>
    clash == bit (place==0) && clash+proper ≤ 1
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[31,1,0]],[[0,0,1]],[[31,1,0]],[[21,0,0]],[[21,1,0]],[[31,1,0]],[[31,0,0]],[[32,0,0]]] := by
  rw [trial.replay checked]
  rfl

def conflicting : BookSite.Evidence Nat
  | .law => some 31
  | .contract => some 32
  | _ => none
theorem noCommon : ¬∃ n, BookSite.resolves obligation (rooms 11 21) .cash conflicting n := by
  rintro ⟨n,h⟩
  have a : 31 = n := h.1 .law 31 rfl
  have b : 32 = n := h.1 .contract 32 rfl
  omega
end P035

namespace P036
/- 2.10/1/1 · 69:37 · Obligations.Audit.BookSite.six
Должник 10, кредитор 20, предоставление 7. Номера мест положительны. Попытка в день 8 своевременна. Годность места отделена от факта получения · Передача недвижимости 7
Сарбаш, место объекта. Применимость специального договорного места установлена отдельно.
Начальные адреса должника и кредитора 11 и 21. Договорный адрес 0 означает отсутствие исключения. Требование о новой попытке касается только места.
Поля фактов · site:объект;overrideAt:специальный адрес;attempt:предложено
Поля ведомости · place:требуется;proper:удовлетворяет;repeatAtSite:место нужно исправить
При смене объекта меняется надлежащее место. Установленное специальное место перекрывает привязку к объекту.
Изменение номера объекта сравнивает альтернативные истории. Движение одного объекта не предполагается. -/
def docketKey : String := "Должник 10, кредитор 20, предоставление 7. Номера мест положительны. Попытка в день 8 своевременна. Годность места отделена от факта получения · Передача недвижимости 7"

def inputs : List Input :=
  [hearing docketKey [31,0,31] 20 20 0,
   hearing docketKey [32,0,31] 20 20 0,
   hearing docketKey [31,0,11] 20 20 0,
   hearing docketKey [31,41,31] 20 20 0,
   hearing docketKey [31,41,41] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let site := ev.history.2.getD 0 0
  let overrideAt := ev.history.2.getD 1 0
  let attempt := ev.history.2.getD 2 0
  let rule : Kind Nat := .immovable site
  let special : Option (Source × Nat) := if on overrideAt then some (.contract,overrideAt) else none
  let required := initialPlace obligation (rooms 11 21) rule special
  one (assessHere required attempt)

def separate (ev : Input) : Outcomes :=
  let site := ev.history.2.getD 0 0
  let overrideAt := ev.history.2.getD 1 0
  let attempt := ev.history.2.getD 2 0
  let defaultSite := site
  let p := if overrideAt == 0 then defaultSite else overrideAt
  one [p,bit (p==attempt),bit (p != attempt)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let overrideAt := ev.history.2.getD 1 0
  match sheet with
  | [place,proper,repeatAtSite] =>
    proper + repeatAtSite == 1 && place > 0 && (overrideAt==0 || place==overrideAt)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[31,1,0]],[[32,0,1]],[[31,0,1]],[[41,0,1]],[[41,1,0]]] := by
  rw [trial.replay checked]
  rfl
end P036

namespace P037
/- 2.10/1/2 · 70:13 · Obligations.Audit.BookSite.six
Должник 10, кредитор 20, предоставление 7. Номера мест положительны. Попытка в день 8 своевременна. Годность места отделена от факта получения · Отгрузка вещи 7 через перевозчика
Сарбаш, передача первому перевозчику. Применимость специального договорного места установлена отдельно.
Склад 31 известен, адреса 11 и 21. Место первого перевозчика 0 при отсутствии перевозки. Договорный адрес 0 означает отсутствие исключения. Требование о новой попытке касается только места.
Поля фактов · carrier:первый перевозчик;overrideAt:специальный адрес;attempt:предложено
Поля ведомости · place:требуется;proper:удовлетворяет;repeatAtSite:место нужно исправить
При перевозке действует пункт передачи первому перевозчику. Без неё при том же складе и осведомлённости возвращается адрес склада.
Срок доставки последним перевозчиком и транспортный риск не оцениваются. -/
def docketKey : String := "Должник 10, кредитор 20, предоставление 7. Номера мест положительны. Попытка в день 8 своевременна. Годность места отделена от факта получения · Отгрузка вещи 7 через перевозчика"

def inputs : List Input :=
  [hearing docketKey [32,0,32] 20 20 0,
   hearing docketKey [0,0,32] 20 20 0,
   hearing docketKey [0,0,31] 20 20 0,
   hearing docketKey [33,0,32] 20 20 0,
   hearing docketKey [32,0,31] 20 20 0,
   hearing docketKey [32,31,32] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let carrier := ev.history.2.getD 0 0
  let overrideAt := ev.history.2.getD 1 0
  let attempt := ev.history.2.getD 2 0
  let rule : Kind Nat := BookSite.kind ⟨if on carrier then some carrier else none,true,31,true⟩
  let special : Option (Source × Nat) := if on overrideAt then some (.contract,overrideAt) else none
  let required := initialPlace obligation (rooms 11 21) rule special
  one (assessHere required attempt)

def separate (ev : Input) : Outcomes :=
  let carrier := ev.history.2.getD 0 0
  let overrideAt := ev.history.2.getD 1 0
  let attempt := ev.history.2.getD 2 0
  let defaultSite := if carrier == 0 then 31 else carrier
  let p := if overrideAt == 0 then defaultSite else overrideAt
  one [p,bit (p==attempt),bit (p != attempt)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let overrideAt := ev.history.2.getD 1 0
  match sheet with
  | [place,proper,repeatAtSite] =>
    proper + repeatAtSite == 1 && place > 0 && (overrideAt==0 || place==overrideAt)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[32,1,0]],[[31,0,1]],[[31,1,0]],[[33,0,1]],[[32,0,1]],[[31,0,1]]] := by
  rw [trial.replay checked]
  rfl
end P037

namespace P038
/- 2.10/1/3 · 70:29 · Obligations.Audit.BookSite.six
Должник 10, кредитор 20, предоставление 7. Номера мест положительны. Попытка в день 8 своевременна. Годность места отделена от факта получения · Склад товара предпринимателя без перевозки
Сарбаш, место изготовления или хранения. Применимость специального договорного места установлена отдельно.
Склад 31. Начальные адреса 11 и 21. Знание кредитора проверяется на дату возникновения. Договорный адрес 0 означает отсутствие исключения. Требование о новой попытке касается только места.
Поля фактов · business:предприниматель;aware:склад известен;overrideAt:специальный адрес;attempt:предложено
Поля ведомости · place:требуется;proper:удовлетворяет;repeatAtSite:место нужно исправить
Оба условия необходимы для адреса 31. При ином обязательном месте 41 знание склада уже не влияет.
Позднейшее сообщение адреса склада отдельно не исследуется. -/
def docketKey : String := "Должник 10, кредитор 20, предоставление 7. Номера мест положительны. Попытка в день 8 своевременна. Годность места отделена от факта получения · Склад товара предпринимателя без перевозки"

def inputs : List Input :=
  [hearing docketKey [1,1,0,31] 20 20 0,
   hearing docketKey [1,0,0,31] 20 20 0,
   hearing docketKey [0,1,0,31] 20 20 0,
   hearing docketKey [1,0,0,11] 20 20 0,
   hearing docketKey [1,1,41,31] 20 20 0,
   hearing docketKey [1,0,41,31] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let business := ev.history.2.getD 0 0
  let aware := ev.history.2.getD 1 0
  let overrideAt := ev.history.2.getD 2 0
  let attempt := ev.history.2.getD 3 0
  let rule : Kind Nat := BookSite.kind ⟨none,on business,31,on aware⟩
  let special : Option (Source × Nat) := if on overrideAt then some (.contract,overrideAt) else none
  let required := initialPlace obligation (rooms 11 21) rule special
  one (assessHere required attempt)

def separate (ev : Input) : Outcomes :=
  let business := ev.history.2.getD 0 0
  let aware := ev.history.2.getD 1 0
  let overrideAt := ev.history.2.getD 2 0
  let attempt := ev.history.2.getD 3 0
  let defaultSite := 11+20*(business*aware)
  let p := if overrideAt == 0 then defaultSite else overrideAt
  one [p,bit (p==attempt),bit (p != attempt)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let overrideAt := ev.history.2.getD 2 0
  match sheet with
  | [place,proper,repeatAtSite] =>
    proper + repeatAtSite == 1 && place > 0 && (overrideAt==0 || place==overrideAt)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[31,1,0]],[[11,0,1]],[[11,0,1]],[[11,1,0]],[[41,0,1]],[[41,0,1]]] := by
  rw [trial.replay checked]
  rfl
end P038

namespace P039
/- 2.10/1/4 · 70:42 · Obligations.Audit.BookSite.six
Должник 10, кредитор 20, предоставление 7. Номера мест положительны. Попытка в день 8 своевременна. Годность места отделена от факта получения · Оплата цены наличными
Сарбаш, адрес кредитора. Применимость специального договорного места установлена отдельно.
Начальные адреса известны. Договорный адрес 0 означает отсутствие исключения. Требование о новой попытке касается только места.
Поля фактов · debtorAt:адрес 10;creditorAt:адрес 20;overrideAt:специальный адрес;attempt:предложено
Поля ведомости · place:требуется;proper:удовлетворяет;repeatAtSite:место нужно исправить
При изменении адреса кредитора надо изменить место. Адрес плательщика на это не влияет.
Платёж наличными отделён от перевода и внесения в депозит. -/
def docketKey : String := "Должник 10, кредитор 20, предоставление 7. Номера мест положительны. Попытка в день 8 своевременна. Годность места отделена от факта получения · Оплата цены наличными"

def inputs : List Input :=
  [hearing docketKey [11,21,0,21] 20 20 0,
   hearing docketKey [11,22,0,21] 20 20 0,
   hearing docketKey [12,21,0,21] 20 20 0,
   hearing docketKey [11,21,0,11] 20 20 0,
   hearing docketKey [11,21,11,11] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let debtorAt := ev.history.2.getD 0 0
  let creditorAt := ev.history.2.getD 1 0
  let overrideAt := ev.history.2.getD 2 0
  let attempt := ev.history.2.getD 3 0
  let rule : Kind Nat := .cash
  let special : Option (Source × Nat) := if on overrideAt then some (.contract,overrideAt) else none
  let required := initialPlace obligation (rooms debtorAt creditorAt) rule special
  one (assessHere required attempt)

def separate (ev : Input) : Outcomes :=
  let creditorAt := ev.history.2.getD 1 0
  let overrideAt := ev.history.2.getD 2 0
  let attempt := ev.history.2.getD 3 0
  let defaultSite := creditorAt
  let p := if overrideAt == 0 then defaultSite else overrideAt
  one [p,bit (p==attempt),bit (p != attempt)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let overrideAt := ev.history.2.getD 2 0
  match sheet with
  | [place,proper,repeatAtSite] =>
    proper + repeatAtSite == 1 && place > 0 && (overrideAt==0 || place==overrideAt)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[21,1,0]],[[22,0,1]],[[21,1,0]],[[21,0,1]],[[11,1,0]]] := by
  rw [trial.replay checked]
  rfl
end P039

namespace P040
/- 2.10/1/5 · 71:9 · Obligations.Audit.BookSite.six
Должник 10, кредитор 20, предоставление 7. Номера мест положительны. Попытка в день 8 своевременна. Годность места отделена от факта получения · Перевод цены на счёт
Сарбаш, место обслуживающего банка кредитора. Применимость специального договорного места установлена отдельно.
Адреса 11 и 21, узел банка 33 задан для нужного счёта. Договорный адрес 0 означает отсутствие исключения. Требование о новой попытке касается только места.
Поля фактов · bank:офис банка;overrideAt:специальный адрес;attempt:предложено
Поля ведомости · place:требуется;proper:удовлетворяет;repeatAtSite:место нужно исправить
Смена офиса меняет место без специального указания. При специальном адресе 21 офис не меняет результата.
Момент зачисления и риски межбанковских переводов не выведены из адреса. -/
def docketKey : String := "Должник 10, кредитор 20, предоставление 7. Номера мест положительны. Попытка в день 8 своевременна. Годность места отделена от факта получения · Перевод цены на счёт"

def inputs : List Input :=
  [hearing docketKey [33,0,33] 20 20 0,
   hearing docketKey [34,0,33] 20 20 0,
   hearing docketKey [33,0,21] 20 20 0,
   hearing docketKey [33,21,21] 20 20 0,
   hearing docketKey [34,21,21] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let bank := ev.history.2.getD 0 0
  let overrideAt := ev.history.2.getD 1 0
  let attempt := ev.history.2.getD 2 0
  let rule : Kind Nat := .wire bank
  let special : Option (Source × Nat) := if on overrideAt then some (.contract,overrideAt) else none
  let required := initialPlace obligation (rooms 11 21) rule special
  one (assessHere required attempt)

def separate (ev : Input) : Outcomes :=
  let bank := ev.history.2.getD 0 0
  let overrideAt := ev.history.2.getD 1 0
  let attempt := ev.history.2.getD 2 0
  let defaultSite := bank
  let p := if overrideAt == 0 then defaultSite else overrideAt
  one [p,bit (p==attempt),bit (p != attempt)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let overrideAt := ev.history.2.getD 1 0
  match sheet with
  | [place,proper,repeatAtSite] =>
    proper + repeatAtSite == 1 && place > 0 && (overrideAt==0 || place==overrideAt)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[33,1,0]],[[34,0,1]],[[33,0,1]],[[21,1,0]],[[21,1,0]]] := by
  rw [trial.replay checked]
  rfl
end P040

namespace P041
/- 2.10/1/6 · 71:32 · Obligations.Audit.BookSite.six
Должник 10, кредитор 20, предоставление 7. Номера мест положительны. Попытка в день 8 своевременна. Годность места отделена от факта получения · Иное исполнение по адресу должника
Сарбаш, остаточный случай. Применимость специального договорного места установлена отдельно.
Нет специального вида обязанности, известны адреса сторон. Договорный адрес 0 означает отсутствие исключения. Требование о новой попытке касается только места.
Поля фактов · debtorAt:адрес 10;creditorAt:адрес 20;overrideAt:специальный адрес;attempt:предложено
Поля ведомости · place:требуется;proper:удовлетворяет;repeatAtSite:место нужно исправить
Смена адреса должника меняет надлежащее место. Адрес кредитора без указания не влияет.
Квалификация как иного исполнения задана. Случай вынесен отдельно от специальных видов. -/
def docketKey : String := "Должник 10, кредитор 20, предоставление 7. Номера мест положительны. Попытка в день 8 своевременна. Годность места отделена от факта получения · Иное исполнение по адресу должника"

def inputs : List Input :=
  [hearing docketKey [11,21,0,11] 20 20 0,
   hearing docketKey [12,21,0,11] 20 20 0,
   hearing docketKey [11,22,0,11] 20 20 0,
   hearing docketKey [11,21,0,21] 20 20 0,
   hearing docketKey [11,21,21,21] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let debtorAt := ev.history.2.getD 0 0
  let creditorAt := ev.history.2.getD 1 0
  let overrideAt := ev.history.2.getD 2 0
  let attempt := ev.history.2.getD 3 0
  let rule : Kind Nat := .other
  let special : Option (Source × Nat) := if on overrideAt then some (.contract,overrideAt) else none
  let required := initialPlace obligation (rooms debtorAt creditorAt) rule special
  one (assessHere required attempt)

def separate (ev : Input) : Outcomes :=
  let debtorAt := ev.history.2.getD 0 0
  let overrideAt := ev.history.2.getD 2 0
  let attempt := ev.history.2.getD 3 0
  let defaultSite := debtorAt
  let p := if overrideAt == 0 then defaultSite else overrideAt
  one [p,bit (p==attempt),bit (p != attempt)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let overrideAt := ev.history.2.getD 2 0
  match sheet with
  | [place,proper,repeatAtSite] =>
    proper + repeatAtSite == 1 && place > 0 && (overrideAt==0 || place==overrideAt)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[11,1,0]],[[12,0,1]],[[11,1,0]],[[11,0,1]],[[21,1,0]]] := by
  rw [trial.replay checked]
  rfl
end P041

namespace P042
/- 2.10/2 · 72:28 · Obligations.Audit.BookSite.allocation
Должник 10, кредитор 20, предоставление 7. Номера мест положительны. Попытка в день 8 своевременна. Годность места отделена от факта получения · Перенос места с 11 на 31 в день 8
Сарбаш о месте исполнения и дополнительных последствиях. Издержки связаны с гл. 2 § 3.
Новая привязка установлена и действует с дня 8. Причинно связанные расходы 9 понесены тогда же. Уведомление в дни 7 или 9 рассматривается отдельно.
Поля фактов · actor:инициатор;notice:сообщение;cut:день
Поля ведомости · place:место;debitD:расход 10;debitC:расход 20;risk:носитель риска;fee:носитель затрат
Инициатор одновременно определяет риск и расход. День сообщения не меняет уже установленной даты действия.
Действительность самого изменения и влияние отсутствия уведомления на убытки не устанавливались. -/
def docketKey : String := "Должник 10, кредитор 20, предоставление 7. Номера мест положительны. Попытка в день 8 своевременна. Годность места отделена от факта получения · Перенос места с 11 на 31 в день 8"

def inputs : List Input :=
  [hearing docketKey [20,7] 8 20 0,
   hearing docketKey [10,7] 8 20 0,
   hearing docketKey [20,9] 8 20 0,
   hearing docketKey [20,7] 7 20 0,
   hearing docketKey [10,7] 7 20 0,
   hearing docketKey [20,9] 10 20 0]

def actual (ev : Input) : Outcomes :=
  let actor := ev.history.2.getD 0 0
  let notice := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let m : BookSite.Move Nat := ⟨11,⟨31,by decide,8,if actor == 10 then .debtor else .creditor⟩,some notice,9⟩
  let x := m.change
  let applies := x.effectiveDay ≤ cut
  one [BookSite.location 11 cut [m],BookSite.charge .debtor cut [m],BookSite.charge .creditor cut [m],if applies then x.additionalRiskBearer obligation else 0,if applies then x.additionalCostBearer obligation else 0]

def separate (ev : Input) : Outcomes :=
  let actor := ev.history.2.getD 0 0
  let cut := ev.cut.day
  if cut < 8 then one [11,0,0,0,0]
  else one [31,if actor == 10 then 9 else 0,if actor == 20 then 9 else 0,actor,actor]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [place,debitD,debitC,risk,fee] =>
    debitD + debitC == 9*bit (place==31) && risk == fee && debitD*debitC == 0
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[31,0,9,20,20]],[[31,9,0,10,10]],[[31,0,9,20,20]],[[11,0,0,0,0]],[[11,0,0,0,0]],[[31,0,9,20,20]]] := by
  rw [trial.replay checked]
  rfl
end P042

end Obligations.Audit.Trial272.Location
