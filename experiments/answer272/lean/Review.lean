import Conditions

/-! Условия отдельных дел. Буква t обозначает время и трактовку.
Столбцы задаются уравнениями. Принимается полный набор связанных строк. -/
namespace Ledger
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-- P133. Моменты внутри дня независимы. Нижний и верхний пределы учитывают оба допустимых порядка, при доказанном равенстве отправка состоялась. -/
def factsP133 (t : Time) (issued claimed : Nat) (q : Ask) : Gate :=
  let earliest := fun x => if x == 9 then 0 else x
  let possible := live t 15 || (live t 14 && (claimed == 9 || atMost (earliest issued) claimed))
  let certain := live t 15 || (live t 14 && issued != 9 && atMost issued (earliest claimed))
  let order := if certain then 1 else put possible 2
  openCase (rule [mark order,tie 0 Term.recorded,due certain 400,due possible 400]) q
def axesP133 : List Row := [[1],[13,14,15],[0],[15],[0],[0],[0,2,9],[1,2,3,9]]
def askP133 : Ask := inspectTwo 2 3
def judgeP133 (t : Time) : Row → Gate
  | [issued,claimed] => factsP133 t issued claimed askP133
  | _ => halt .shape
def P133 : Guard := profile axesP133 judgeP133

/-- P134. Совместимость пояснения с основным письмом и наличие акта проверяются по различным видам документов. -/
def factsP134 (t : Time) (enclosure text link : Nat) (q : Ask) : Gate :=
  let excluded := off text && off link
  let pending := off text && link == 2
  let reason := if excluded then 3 else if off enclosure then 2 else if pending then 4 else 1
  openCase (rule [mark reason,tie 0 (fun x => .state (on x))]) q
def axesP134 : List Row := [[1],[14],[0],[14],[0],[0],[0,1],[0,1],[0,1,2]]
def askP134 : Ask := restrict [(0,[4])] (inspectOne 1)
def judgeP134 (t : Time) : Row → Gate
  | [enclosure,text,link] => factsP134 t enclosure text link askP134
  | _ => halt .shape
def P134 : Guard := profile axesP134 judgeP134

/-- P135. Условие о получении изменяет значимую дату. При отправке граничный момент включён. -/
def factsP135 (t : Time) (sent moment bound receipt : Nat) (q : Ask) : Gate :=
  let day := if on receipt then 16 else sent
  let within := day < 15 || (day == 15 && (off bound || atMost moment 2))
  openCase (rule [mark day,holds within,triggered 1 400]) q
def axesP135 : List Row := [[1],[16],[0],[16],[0],[0],[14,15,16],[2,3],[0,1],[0,1]]
def askP135 : Ask := inspectOne 0
def judgeP135 (t : Time) : Row → Gate
  | [sent,moment,bound,receipt] => factsP135 t sent moment bound receipt askP135
  | _ => halt .shape
def P135 : Guard := profile axesP135 judgeP135

/-- P136. Для сообщения о вызове проверяются адресат и граница времени. Неполученная копия образует отдельное действие. -/
def factsP136 (t : Time) (day moment correct known : Nat) (q : Ask) : Gate :=
  let delivered := day != 0 && on correct
  let immediate := delivered && day == 13 && moment == 1
  let timely := immediate || (on known && delivered && day == 13 && atMost moment 2)
  let decision := if timely then 1 else if on known then 2 else 3
  let tasks := if !delivered then 3 else bit (before day 14)
  openCase (rule [mark decision,mark tasks,holds delivered]) q
def axesP136 : List Row := [[1],[14],[0],[14],[0],[0],[0,13,14],[1,2],[0,1],[0,1]]
def askP136 : Ask := inspectOne 0
def judgeP136 (t : Time) : Row → Gate
  | [day,moment,correct,known] => factsP136 t day moment correct known askP136
  | _ => halt .shape
def P136 : Guard := profile axesP136 judgeP136

/-- P137. При недопустимой продолжительности дата неприменима. Иначе нужен первый открытый день после установленного срока проверки. -/
def factsP137 (t : Time) (clause span closed : Nat) (q : Ask) : Gate :=
  let period := if on clause then span else 5
  let validPeriod := between 1 period 30
  let endDay := 14 + period + bit (on closed && 14+period == 19)
  let doc := rule [holds validPeriod,due validPeriod 15,due validPeriod endDay,holds (validPeriod && before endDay t.cut)]
  openCase doc (if validPeriod then q else fun _ => .inapplicable)
def axesP137 : List Row := [[1],[20],[0],[20],[0],[0],[0,1],[0,1,5,30,31],[0,1]]
def askP137 : Ask := restrict [(0,[0])] (inspectOne 2)
def judgeP137 (t : Time) : Row → Gate
  | [clause,span,closed] => factsP137 t clause span closed askP137
  | _ => halt .shape
def P137 : Guard := wider axesP137 7 (fun _ => true) judgeP137

/-- P138. При неясной связи приложения проверяются оба возможных начала. Однозначная дата требует совпадения концов. -/
def factsP138 (t : Time) (together arrival empty : Nat) (q : Ask) : Gate :=
  let supplement := !on empty && together != 0
  let earliest := if on together && off empty then arrival else 13
  let latest := if supplement then arrival else 13
  let same := earliest == latest
  openCase (rule [holds same,mark (earliest+5),mark (latest+5),due same (earliest+5)]) q
def axesP138 : List Row := [[1],[18],[0],[18],[0],[0],[0,1,2],[13,14,16],[0,1]]
def askP138 : Ask := restrict [(0,[0])] (inspectOne 3)
def judgeP138 (t : Time) : Row → Gate
  | [together,arrival,empty] => factsP138 t together arrival empty askP138
  | _ => halt .shape
def P138 : Guard := profile axesP138 judgeP138

/-- P139. Совместимость двух точек с монотонным переносом не быстрее платежа. Границы убытка задают обратные границы банка. -/
def factsP139 (t : Time) (paid loss probe : Nat) (q : Ask) : Gate :=
  let coherent := between 30 loss (30+(paid-40))
  let low := max 30 (loss - (paid-probe))
  let high := min (30 + (probe-40)) (loss + (probe-paid))
  let totalLoss := put coherent 60
  openCase (rule [holds coherent,due coherent low,due coherent high,balance totalLoss 2,balance totalLoss 1]) q
def axesP139 : List Row := [[1],[20],[0],[20],[0],[0],[50,60],[29,30,40,45],[40,50,60]]
def askP139 : Ask := inspectOne 0
def judgeP139 (t : Time) : Row → Gate
  | [paid,loss,probe] => factsP139 t paid loss probe askP139
  | _ => halt .shape
def P139 : Guard := profile axesP139 judgeP139

/-- P140. Встреча двух мотивов не задаёт порядка их записи. Узкий отказ с нулём доказуем при обоих чтениях. -/
def factsP140 (t : Time) (limit act suspension : Nat) (q : Ask) : Gate :=
  let overdue := before limit 5
  let missing := off act
  let refuse := overdue || missing
  let route := if refuse then 3 else 1+suspension
  let ordinary := rule [mark route,holds overdue,holds missing,due (!refuse) 17]
  if overdue && missing then .stop .evidence (.value (.pair 3 0)) else openCase ordinary q refuse
def axesP140 : List Row := [[1],[33],[0],[33],[0],[0],[4,5],[0,1],[0,1]]
def askP140 : Ask := inspectTwo 0 3
def judgeP140 (t : Time) : Row → Gate
  | [limit,act,suspension] => factsP140 t limit act suspension askP140
  | _ => halt .shape
def P140 : Guard := profile axesP140 judgeP140

/-- P141. Законность начала паузы сохраняет значение после истечения семи дней. Предел удержания проверяется по срезу. -/
def factsP141 (t : Time) (support known span : Nat) (q : Ask) : Gate :=
  let unavailable := off support || before 33 known
  let authorized := on support && !unavailable && atMost span 7
  let uncertain := !authorized && !unavailable
  let ongoing := !live t 41
  let tag := put ongoing (bit authorized + put uncertain 2)
  let route := if authorized then (if ongoing then 2 else 5) else if ongoing && uncertain then 4 else 1
  openCase (rule [mark tag,mark route,due (tag == 1) 17]) q
def axesP141 : List Row := [[1],[34,40,41],[0],[41],[0],[0],[0,1,2],[32,34],[7,8]]
def askP141 : Ask := restrict [(0,[2])] (inspectOne 2)
def judgeP141 (t : Time) : Row → Gate
  | [support,known,span] => factsP141 t support known span askP141
  | _ => halt .shape
def P141 : Guard := profile axesP141 judgeP141

/-- P142. Отказ направлен бенефициару. Полнота двух уведомлений о паузе проверяется по адресатам раздельно. -/
def factsP142 (t : Time) (recipient arrival period delivered : Nat) (q : Ask) : Gate :=
  let correct := recipient == 3
  let timely := correct && atMost arrival 37
  openCase (rule [left 2 (bit timely),holds correct,holds (on period),holds (on delivered)]) q
def axesP142 : List Row := [[1],[42],[0],[42],[0],[0],[0,3],[36,37,38],[0,1],[0,1]]
def askP142 : Ask := inspectOne 1
def judgeP142 (t : Time) : Row → Gate
  | [recipient,arrival,period,delivered] => factsP142 t recipient arrival period delivered askP142
  | _ => halt .shape
def P142 : Guard := profile axesP142 judgeP142

end Ledger
