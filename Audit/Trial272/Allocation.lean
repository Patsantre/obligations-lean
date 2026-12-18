import Audit.Trial272.Kernel
import Audit.BookImputeChoice
import Audit.BookImputeGroup

namespace Obligations.Audit.Trial272.Allocation
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open PaymentAllocation BookImpute
def sharesOf (p : Pair) (n : Nat) : Outcomes :=
  match choose p with
  | .error _ => one [0,0,0,0,0]
  | .ok o =>
    match o.allocate ⟨60,40⟩ n with
    | .error _ => []
    | .ok a => one [1,a.val.first,a.val.second,60-a.val.first,40-a.val.second]

namespace P050
/- 2.15/1 · 82:36 · Obligations.Audit.BookImpute.priority
Должник 10, кредитор 20, однородные обязательства 7 и 8 с остатками 60 и 40. Один недостаточный платёж · Указание должника в пользу долга 8
Сарбаш об определении назначения исполнения должником. Неясное промедление и отсутствие сведений о восприятии выделены отдельно.
Оба долга без обеспечения, 7 созрел раньше. Указание при уплате 1, без промедления после 2, позднее 3, срок неясен 4. Восприятие 0 нет, 1 есть, 2 неизвестно. При неопределённости нули суммы означают отсутствие установленного распределения.
Поля фактов · stage:момент;received:восприятие;paid:платёж
Поля ведомости · closed:определено;toFirst:на 7;toSecond:на 8;firstDue:остаток 7;secondDue:остаток 8
Воспринятое без промедления указание направляет деньги на 8. Позднее или не дошедшее уступает хронологии. Неясное оставляет вопрос открытым.
Своевременность как квалификация установлена извне. Споры о доказательствах не разрешены. -/
def docketKey : String := "Должник 10, кредитор 20, однородные обязательства 7 и 8 с остатками 60 и 40. Один недостаточный платёж · Указание должника в пользу долга 8"

def inputs : List Input :=
  [hearing docketKey [2,1,30] 20 20 0,
   hearing docketKey [3,1,30] 20 20 0,
   hearing docketKey [1,1,30] 20 20 0,
   hearing docketKey [2,0,30] 20 20 0,
   hearing docketKey [2,2,30] 20 20 0,
   hearing docketKey [4,1,30] 20 20 0,
   hearing docketKey [2,1,40] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let stage := ev.history.2.getD 0 0
  let received := ev.history.2.getD 1 0
  let paid := ev.history.2.getD 2 0
  let t : Time := match stage with | 1 => .during | 2 => .prompt | 3 => .late | _ => .unclear
  let m := BookImpute.Notice.sent .oral .second (if received == 2 then none else some (on received)) t
  sharesOf ⟨m,.usual,fun _ => some false,some (.dated 5 8)⟩ paid

def separate (ev : Input) : Outcomes :=
  let stage := ev.history.2.getD 0 0
  let received := ev.history.2.getD 1 0
  let paid := ev.history.2.getD 2 0
  if received == 0 || stage == 3 then one [1,paid,0,60-paid,40]
  else if stage == 4 || received == 2 then one [0,0,0,0,0]
  else one [1,0,paid,60,40-paid]

def balance (ev : Input) (sheet : Record) : Bool :=
  let paid := ev.history.2.getD 2 0
  match sheet with
  | [closed,toFirst,toSecond,firstDue,secondDue] =>
    if closed == 0 then toFirst+toSecond+firstDue+secondDue == 0 else toFirst+firstDue==60 && toSecond+secondDue==40 && toFirst+toSecond==paid
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,0,30,60,10]],[[1,30,0,30,40]],[[1,0,30,60,10]],[[1,30,0,30,40]],[[0,0,0,0,0]],[[0,0,0,0,0]],[[1,0,40,60,0]]] := by
  rw [trial.replay checked]
  rfl
end P050

namespace P051
/- 2.15/2 · 84:23 · Obligations.Audit.BookImpute.unsecured
Должник 10, кредитор 20, однородные обязательства 7 и 8 с остатками 60 и 40. Один недостаточный платёж · Отсутствие назначения, один из двух долгов обеспечен
Сарбаш о приоритете необеспеченного долга и последующем сравнении дат.
Долг 7 созрел в день 8, долг 8 в день 5. Нет назначения и специальных правил. Обеспечение 0 отсутствует, 1 есть, 2 неизвестно. Нулевые остатки при открытом ответе являются пропусками.
Поля фактов · s1:обеспечение 7;s2:обеспечение 8;paid:платёж
Поля ведомости · closed:определено;toFirst:на 7;toSecond:на 8;firstDue:остаток 7;secondDue:остаток 8
Если долг 7 не обеспечен, он может обойти более ранний долг 8. При равном статусе выигрывает 8. Остаток сверх первого предела уходит на другой долг.
Способ квалификации конкретной обеспечительной сделки не определяется. -/
def docketKey : String := "Должник 10, кредитор 20, однородные обязательства 7 и 8 с остатками 60 и 40. Один недостаточный платёж · Отсутствие назначения, один из двух долгов обеспечен"

def inputs : List Input :=
  [hearing docketKey [0,1,30] 20 20 0,
   hearing docketKey [1,1,30] 20 20 0,
   hearing docketKey [0,0,30] 20 20 0,
   hearing docketKey [1,0,30] 20 20 0,
   hearing docketKey [2,1,30] 20 20 0,
   hearing docketKey [0,1,70] 20 20 0,
   hearing docketKey [1,1,70] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let s1 := ev.history.2.getD 0 0
  let s2 := ev.history.2.getD 1 0
  let paid := ev.history.2.getD 2 0
  let flag := fun n => if n == 2 then none else some (on n)
  let sec := fun s : Side => flag (if s == .first then s1 else s2)
  sharesOf ⟨.absent,.usual,sec,some (.dated 8 5)⟩ paid

def separate (ev : Input) : Outcomes :=
  let s1 := ev.history.2.getD 0 0
  let s2 := ev.history.2.getD 1 0
  let paid := ev.history.2.getD 2 0
  if s1 == 2 || s2 == 2 then one [0,0,0,0,0]
  else
    let x := if s1 < s2 then min 60 paid else paid-40
    one [1,x,paid-x,60-x,40-(paid-x)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let paid := ev.history.2.getD 2 0
  match sheet with
  | [closed,toFirst,toSecond,firstDue,secondDue] =>
    if closed == 0 then toFirst+toSecond+firstDue+secondDue == 0 else toFirst+firstDue==60 && toSecond+secondDue==40 && toFirst+toSecond==paid
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,30,0,30,40]],[[1,0,30,60,10]],[[1,0,30,60,10]],[[1,0,30,60,10]],[[0,0,0,0,0]],[[1,60,10,0,30]],[[1,30,40,30,0]]] := by
  rw [trial.replay checked]
  rfl
end P051

namespace P052
/- 2.15/3 · 85:12 · Obligations.Audit.BookImpute.exact_shares
Должник 10, кредитор 20, однородные обязательства 7 и 8 с остатками 60 и 40. Один недостаточный платёж · Три равноприоритетных долга с добавлением требования 9 на 100
Сарбаш о пропорциональном распределении. Целые единицы и запрет автоматического округления в реконструкции.
Долги 60, 40 и 100. Сроки, обеспеченность и приоритет совпадают. Излишка нет. Если доля не представима, платёж оставлен целиком до разрешения округления.
Поля фактов · paid:внесено
Поля ведомости · exactHere:точно;firstPart:на 7;secondPart:на 8;thirdPart:на 9;held:ожидает
Пятьдесят распределяется 15, 10, 25. При платеже 51 усечение теряет единицу. Уже для 1 единственного точного разложения нет.
Удержание до выяснения является способом учёта неопределённости. Правило выбора получателя остатка открыто. -/
def docketKey : String := "Должник 10, кредитор 20, однородные обязательства 7 и 8 с остатками 60 и 40. Один недостаточный платёж · Три равноприоритетных долга с добавлением требования 9 на 100"

def inputs : List Input :=
  [hearing docketKey [50] 20 20 0,
   hearing docketKey [51] 20 20 0,
   hearing docketKey [10] 20 20 0,
   hearing docketKey [1] 20 20 0,
   hearing docketKey [200] 20 20 0,
   hearing docketKey [0] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let paid := ev.history.2.getD 0 0
  let xs := [60,40,100]
  let den := BookImpute.total xs
  let parts := divide den paid xs
  if xs.all (fun x => (paid*x)%den == 0) then one ([1] ++ parts ++ [0]) else one [0,0,0,0,paid]

def separate (ev : Input) : Outcomes :=
  let paid := ev.history.2.getD 0 0
  if paid%10 == 0 then
    let k := paid/10
    one [1,3*k,2*k,5*k,0]
  else one [0,0,0,0,paid]

def balance (ev : Input) (sheet : Record) : Bool :=
  let paid := ev.history.2.getD 0 0
  match sheet with
  | [exactHere,firstPart,secondPart,thirdPart,held] =>
    firstPart+secondPart+thirdPart+held == paid && (exactHere == 0 || (firstPart*10 == paid*3 && secondPart*5 == paid && thirdPart*2 == paid))
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,15,10,25,0]],[[0,0,0,0,51]],[[1,3,2,5,0]],[[0,0,0,0,1]],[[1,60,40,100,0]],[[1,0,0,0,0]]] := by
  rw [trial.replay checked]
  rfl

theorem exactBoundary (n : Nat) (ok : n ≤ 200) (ys : List Nat) :
    scaled 200 n [60,40,100] ys ↔ 10 ∣ n ∧ ys = divide 200 n [60,40,100] := by
  rw [exact_shares _ _ _ _ ok (by decide)]
  simp [fits]
  omega
end P052

end Obligations.Audit.Trial272.Allocation
