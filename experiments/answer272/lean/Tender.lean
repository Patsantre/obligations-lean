import Conditions

/-! Условия отдельных дел. Буква t обозначает время и трактовку.
Столбцы задаются уравнениями. Принимается полный набор связанных строк. -/
namespace Ledger
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-- P025. Письмо самого кредитора и специальный порядок исключают нотариальный запрос по разным причинам. -/
def factsP025 (t : Time) (agent channel reply seal ready : Nat) (q : Ask) : Gate :=
  let direct := off agent
  let ordinary := off channel
  let answerInTime := live t 6 && (on reply || on seal)
  let outstanding := !(direct || (ordinary && answerInTime))
  openCase (rule [holds (outstanding && ordinary),holds outstanding,holds (outstanding && on ready)]) q
def axesP025 : List Row := [[1],[5,6],[0],[20],[0],[0],[0,1],[0,1],[0,1],[0,1],[0,1]]
def askP025 : Ask := inspectOne 2
def judgeP025 (t : Time) : Row → Gate
  | [agent,channel,reply,seal,ready] => factsP025 t agent channel reply seal ready askP025
  | _ => halt .shape
def P025 : Guard := profile axesP025 judgeP025

/-- P026. Приём предложенного платежа зависит от поручения, просрочка при отказе дополнительно требует осведомлённости. -/
def factsP026 (t : Time) (mandate proper rejected : Nat) (q : Ask) : Gate :=
  let must := mandate > 0 && on proper
  openCase (rule [holds must,tie 0 Term.recorded,holds (must && on rejected && mandate == 2)]) q
def axesP026 : List Row := [[1],[20],[0],[20],[0],[0],[0,1,2],[0,1],[0,1]]
def askP026 : Ask := inspectOne 0
def judgeP026 (t : Time) : Row → Gate
  | [mandate,proper,rejected] => factsP026 t mandate proper rejected askP026
  | _ => halt .shape
def P026 : Guard := profile axesP026 judgeP026

/-- P027. До дня 9 сравниваются особый интерес соседа и общее основание. Задержка проверяется по бесспорному пути. -/
def factsP027 (t : Time) (day interest rejected : Nat) (q : Ask) : Gate :=
  let late := before 8 day
  openCase (rule [holds (on interest || late),holds late,holds (late && on rejected)]) q
def axesP027 : List Row := [[1],[20],[0],[20],[0],[0],[7,8,9],[0,1],[0,1]]
def askP027 : Ask := inspectOne 0
def judgeP027 (t : Time) : Row → Gate
  | [day,interest,rejected] => factsP027 t day interest rejected askP027
  | _ => halt .shape
def P027 : Guard := profile axesP027 judgeP027

/-- P028. Личное исполнение исключает замену. При скрытом поручении просрочка кредитора не установлена. -/
def factsP028 (t : Time) (personal mandate proper : Nat) (q : Ask) : Gate :=
  let can := off personal && on proper
  openCase (rule [holds (can && mandate != 0),tie 0 Term.recorded,holds (can && mandate == 2)]) q
def axesP028 : List Row := [[1],[20],[0],[20],[0],[0],[0,1],[0,1,2],[0,1]]
def askP028 : Ask := inspectOne 0
def judgeP028 (t : Time) : Row → Gate
  | [personal,mandate,proper] => factsP028 t personal mandate proper askP028
  | _ => halt .shape
def P028 : Guard := profile axesP028 judgeP028

/-- P029. Получение и созревание должны быть к срезу. Погашаются две встречные суммы в одном размере по первой продаже. -/
def factsP029 (t : Time) (mandate received ban counter : Nat) (q : Ask) : Gate :=
  let qualifies := on mandate && off ban && live t (max received 10)
  let limit := put qualifies 100
  openCase (rule [due qualifies 10,least limit counter,balance 100 1,balance counter 1,tie 1 Term.recorded]) q
def axesP029 : List Row := [[1],[9,10,13,14],[0],[20],[0],[0],[0,1],[8,13,14,15],[0,1],[80,120]]
def askP029 : Ask := inspectOne 1
def judgeP029 (t : Time) : Row → Gate
  | [mandate,received,ban,counter] => factsP029 t mandate received ban counter askP029
  | _ => halt .shape
def P029 : Guard := profile axesP029 judgeP029

/-- P030. Распределение по очередям. Главная сумма 35 стоит после первых 15. Дарение и собственный долг не порождают перехода. -/
def factsP030 (t : Time) (paid basis : Nat) (q : Ask) : Gate :=
  let principal := min (paid-15) 35
  openCase (rule [least paid 54,left 35 principal,due (off basis) principal,balance 54 0,tie 0 (fun moved => .excess paid moved)]) q
def axesP030 : List Row := [[1],[20],[0],[20],[0],[0],[0,15,16,25,54,60],[0,1,2]]
def askP030 : Ask := inspectOne 2
def judgeP030 (t : Time) : Row → Gate
  | [paid,basis] => factsP030 t paid basis askP030
  | _ => halt .shape
def P030 : Guard := wider axesP030 6 (fun _ => true) judgeP030

/-- P031. В системном чтении исключение о возложении касается только недостатка. -/
def factsP031 (t : Time) (delegated special defect day own : Nat) (q : Ask) : Gate :=
  let assigned := on delegated && off special && off t.mode
  let who := if assigned then 10 else 30
  let delay := on own && before 8 day
  openCase (rule [due (on defect) who,due delay 10,over (put delay day) 8]) q
def axesP031 : List Row := [[1],[20],[0],[20],[0],[0,1],[0,1],[0,1],[0,1],[8,10],[0,1]]
def askP031 : Ask := inspectTwo 0 1
def judgeP031 (t : Time) : Row → Gate
  | [delegated,special,defect,day,own] => factsP031 t delegated special defect day own askP031
  | _ => halt .shape
def P031 : Guard := profile axesP031 judgeP031

/-- P032. Срок только при полной оплате. Конец определяется ближайшим открытым днём в данном календаре. -/
def factsP032 (t : Time) (received amount : Nat) (q : Ask) : Gate :=
  let credit := 6 + put (live t received) amount
  let starts := credit == 10
  let endDay := ((List.range 3).map (fun n => received+7+n)).find? (fun d => ![13,14].contains d)
  let last := endDay.getD (received+7)
  let sheet := rule [mark credit,due starts (received+1),due starts last,over (put starts t.cut) last]
  openCase sheet (fun r => if r.getD 0 0 < 10 || off (r.getD 1 0) then .unknown else inspectOne 2 r)
def axesP032 : List Row := [[1],[5,6,15,16],[0],[20],[0],[0],[5,6,7],[3,4]]
def askP032 : Ask := inspectOne 2
def judgeP032 (t : Time) : Row → Gate
  | [received,amount] => factsP032 t received amount askP032
  | _ => halt .shape
def P032 : Guard := profile axesP032 judgeP032

/-- P033. Доставленное требование запускает семь дней. Будущее письмо не устраняет молчание на дату вопроса. -/
def factsP033 (t : Time) (msg : Nat) (q : Ask) : Gate :=
  let delivered := msg != 0 && live t msg
  openCase (rule [due delivered (msg+1),due delivered (msg+7),holds (!delivered && before 4 t.cut)]) q
def axesP033 : List Row := [[1],[4,5,6,12],[0],[20],[0],[0],[0,5,6]]
def askP033 : Ask := inspectOne 2
def judgeP033 (t : Time) : Row → Gate
  | [msg] => factsP033 t msg askP033
  | _ => halt .shape
def P033 : Guard := profile axesP033 judgeP033

/-- P034. Отдельные основания невозможности зачёта. Погашение одновременно меняет обе книги на 60. -/
def factsP034 (t : Time) (permit ban : Nat) (q : Ask) : Gate :=
  let start := max 4 (if on permit then 2 else 8)
  let premature := !live t start
  let setoff := !premature && off ban
  openCase (rule [holds premature,due setoff start,due setoff 60,balance 100 2,balance 60 2]) q
def axesP034 : List Row := [[1],[4,7,8,10],[0],[20],[0],[0],[0,1],[0,1]]
def askP034 : Ask := inspectOne 2
def judgeP034 (t : Time) : Row → Gate
  | [permit,ban] => factsP034 t permit ban askP034
  | _ => halt .shape
def P034 : Guard := profile axesP034 judgeP034

end Ledger
