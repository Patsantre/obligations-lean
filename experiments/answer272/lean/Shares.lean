import Conditions

/-! Условия отдельных дел. Буква t обозначает время и трактовку.
Столбцы задаются уравнениями. Принимается полный набор связанных строк. -/
namespace Ledger
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-- P049. Очередь погашается по мере исчерпания средств. Комиссия увеличивает расход отправителя вне погашения. -/
def factsP049 (t : Time) (paid charge firstPrincipal : Nat) (q : Ask) : Gate :=
  let lead := put (on firstPrincipal) 35
  let mainStart := put (off firstPrincipal) 15
  openCase (rule [left 10 (paid-lead),left 5 (paid-lead-10),left 35 (paid-mainStart),left 4 (paid-50),over paid 54,mark (paid+charge)]) q
def axesP049 : List Row := [[1],[20],[0],[20],[0],[0],[9,10,25,51,60],[0,2],[0,1]]
def askP049 : Ask := inspectOne 2
def judgeP049 (t : Time) : Row → Gate
  | [paid,charge,firstPrincipal] => factsP049 t paid charge firstPrincipal askP049
  | _ => halt .shape
def P049 : Guard := wider axesP049 6 (fun _ => true) judgeP049

/-- P050. К определившемуся распределению ведёт либо своевременно воспринятое назначение, либо его установленное отсутствие. -/
def factsP050 (t : Time) (phase heard paid : Nat) (q : Ask) : Gate :=
  let earlier := phase == 3 || off heard
  let directed := phase < 3 && on heard
  openCase (allocate (earlier || directed) earlier paid) q
def axesP050 : List Row := [[1],[20],[0],[20],[0],[0],[1,2,3,4],[0,1,2],[30,40]]
def askP050 : Ask := restrict [(0,[0])] (inspectOne 3)
def judgeP050 (t : Time) : Row → Gate
  | [phase,heard,paid] => factsP050 t phase heard paid askP050
  | _ => halt .shape
def P050 : Guard := profile axesP050 judgeP050

/-- P051. Долг 7 получает приоритет при единственном обеспеченном долге 8. Неизвестная обеспеченность сохраняет исходный пробел ведомости. -/
def factsP051 (t : Time) (secA secB paid : Nat) (q : Ask) : Gate :=
  openCase (allocate (secA != 2) (off secA && on secB) paid) q
def axesP051 : List Row := [[1],[20],[0],[20],[0],[0],[0,1,2],[0,1],[30,70]]
def askP051 : Ask := restrict [(0,[0])] (inspectOne 2)
def judgeP051 (t : Time) : Row → Gate
  | [secA,secB,paid] => factsP051 t secA secB paid askP051
  | _ => halt .shape
def P051 : Guard := profile axesP051 judgeP051

/-- P052. Единая пропорция для трёх долей. Невыразимость хотя бы одной доли оставляет весь платёж в ожидании. -/
def factsP052 (t : Time) (paid : Nat) (q : Ask) : Gate :=
  let exactPay := [60,40,100].all (fun n => (paid*n) % 200 == 0)
  let distributed := put exactPay paid
  openCase (rule [holds exactPay,share (60*distributed) 200,share (40*distributed) 200,share (100*distributed) 200,left paid distributed]) q
def axesP052 : List Row := [[1],[20],[0],[20],[0],[0],[0,1,10,50,51,200]]
def askP052 : Ask := inspectOne 4
def judgeP052 (t : Time) : Row → Gate
  | [paid] => factsP052 t paid askP052
  | _ => halt .shape
def P052 : Guard := profile axesP052 judgeP052

/-- P053. До истечения срока выбирает должник заявлением или исполнением. Затем выбор переходит кредитору. -/
def factsP053 (t : Time) (day action item : Nat) (q : Ask) : Gate :=
  let whose := if before 8 day then 20 else 10
  let proper := (if action == 1 then 20 else 10) == whose
  openCase (rule [mark whose,holds proper,triggered 1 item]) q
def axesP053 : List Row := [[1],[20],[0],[20],[0],[0],[7,8,9],[1,2,3],[7,8]]
def askP053 : Ask := inspectOne 0
def judgeP053 (t : Time) : Row → Gate
  | [day,action,item] => factsP053 t day action item askP053
  | _ => halt .shape
def P053 : Guard := profile axesP053 judgeP053

/-- P054. После перехода к должнику требуется исполнение, прежнему управомоченному было достаточно заявления. -/
def factsP054 (t : Time) (holder day action item : Nat) (q : Ask) : Gate :=
  let holderNow := if before 8 day then 10 else holder
  let required := if holderNow == 10 then 2 else if holderNow == 20 then 1 else 4
  openCase (rule [mark holderNow,holds (action == required),triggered 1 item]) q
def axesP054 : List Row := [[1],[20],[0],[20],[0],[0],[20,30],[8,9],[1,2,3,4],[7,8]]
def askP054 : Ask := inspectOne 0
def judgeP054 (t : Time) : Row → Gate
  | [holder,day,action,item] => factsP054 t holder day action item askP054
  | _ => halt .shape
def P054 : Guard := profile axesP054 judgeP054

/-- P055. В двух чтениях разная граница начала. Ожидание, требование, замена и завершение взаимоисключающие. -/
def factsP055 (t : Time) (start receipt : Nat) (q : Ask) : Gate :=
  let endWindow := if on t.mode then t.cut else min 8 t.cut
  let inProgress := between 1 start endWindow
  let complete := inProgress && on receipt && live t 12
  openCase (rule [holds (!inProgress && live t 9),holds (inProgress && !complete),holds complete,holds (!inProgress && !live t 9)]) q
def axesP055 : List Row := [[1],[8,9,12],[0],[20],[0],[0,1],[0,8,9],[0,1]]
def askP055 : Ask := inspectOne 0
def judgeP055 (t : Time) : Row → Gate
  | [start,receipt] => factsP055 t start receipt askP055
  | _ => halt .shape
def P055 : Guard := profile axesP055 judgeP055

/-- P056. Допустимость требовать ремонт отдельно от денег зависит от структуры обещанного. -/
def factsP056 (t : Time) (wording remedy : Nat) (q : Ask) : Gate :=
  let service := before wording 2
  openCase (rule [unit,holds service,due (off remedy) 100,holds (off remedy || service)]) q
def axesP056 : List Row := [[1],[20],[0],[20],[0],[0],[0,1,2,3],[0,1]]
def askP056 : Ask := inspectTwo 0 1
def judgeP056 (t : Time) : Row → Gate
  | [wording,remedy] => factsP056 t wording remedy askP056
  | _ => halt .shape
def P056 : Guard := profile axesP056 judgeP056

/-- P057. Все совместимые целые разложения по четырём парам. Нельзя составить строку из разных разложений. -/
def factsP057 (t : Time) (x y : Nat) (q : Ask) : Gate :=
  openCase (matrices x y) q
def axesP057 : List Row := [[1],[20],[0],[20],[0],[0],[0,1,2],[0,1,2]]
def askP057 : Ask := inspectOne 0
def judgeP057 (t : Time) : Row → Gate
  | [x,y] => factsP057 t x y askP057
  | _ => halt .shape
def P057 : Guard := profile axesP057 judgeP057

/-- P058. Независимые основания солидарности. Требование части проверяется отдельно от полного предела. -/
def factsP058 (t : Time) (law clause indivisible business exception : Nat) (q : Ask) : Gate :=
  let joint := [law,clause,indivisible].any on || (on business && off exception)
  let limit := if joint then 100 else 50
  openCase (rule [holds joint,mark limit,holds (off indivisible && atMost 80 limit)]) q
def axesP058 : List Row := [[1],[20],[0],[20],[0],[0],[0,1],[0,1],[0,1],[0,1],[0,1]]
def askP058 : Ask := inspectOne 2
def judgeP058 (t : Time) : Row → Gate
  | [law,clause,indivisible,business,exception] => factsP058 t law clause indivisible business exception askP058
  | _ => halt .shape
def P058 : Guard := profile axesP058 judgeP058

/-- P059. Независимые пределы противоположных сторон. Запрет солидарности на одной стороне не дробит требование автоматически с обеих. -/
def factsP059 (t : Time) (debtors creditors : Nat) (q : Ask) : Gate :=
  let version := fun (split : Bool) => rule [share 100 (1 + bit split),share 100 (1+creditors),mark 100]
  openCase (refineFact debtors version) q
def axesP059 : List Row := [[1],[20],[0],[20],[0],[0],[0,1,2],[0,1]]
def askP059 : Ask := inspectOne 0
def judgeP059 (t : Time) : Row → Gate
  | [debtors,creditors] => factsP059 t debtors creditors askP059
  | _ => halt .shape
def P059 : Guard := profile axesP059 judgeP059

/-- P060. Все требования проверяются в пределах одного остатка. Неотправленное требование не учитывается. -/
def factsP060 (t : Time) (paid parties request : Nat) (q : Ask) : Gate :=
  let permitted := between 1 request (100-paid)
  openCase (rule [holds permitted,due permitted parties,due permitted request,left 100 paid]) q
def axesP060 : List Row := [[1],[20],[0],[20],[0],[0],[0,40,41,100],[1,2],[0,60,61]]
def askP060 : Ask := restrict [(0,[0])] (inspectOne 2)
def judgeP060 (t : Time) : Row → Gate
  | [paid,parties,request] => factsP060 t paid parties request askP060
  | _ => halt .shape
def P060 : Guard := profile axesP060 judgeP060

/-- P061. Минимум одновременно покрывает первый запрос и уплату со вторым запросом. Предъявление не означает уплату. -/
def factsP061 (t : Time) (paid additional judgment : Nat) (q : Ask) : Gate :=
  let threshold := max 80 (paid + additional)
  openCase (rule [mark threshold,holds (additional != 0 && atMost threshold 100),left 100 paid,tie 2 Term.recorded]) q
def axesP061 : List Row := [[1],[20],[0],[20],[0],[0],[30,40],[0,30,60,61],[0,1]]
def askP061 : Ask := inspectOne 0
def judgeP061 (t : Time) : Row → Gate
  | [paid,additional,judgment] => factsP061 t paid additional judgment askP061
  | _ => halt .shape
def P061 : Guard := profile axesP061 judgeP061

/-- P062. Персональная давность не изменяет второе требование. Денежный предел и общее возражение действуют на обоих. -/
def factsP062 (t : Time) (expired pleaded commonIssue paid : Nat) (q : Ask) : Gate :=
  let funds := off commonIssue && atMost (paid+60) 100
  openCase (rule [holds (funds && !(on expired && on pleaded)),holds funds,left 100 paid]) q
def axesP062 : List Row := [[1],[20],[0],[20],[0],[0],[0,1],[0,1],[0,1],[0,40,41]]
def askP062 : Ask := inspectOne 1
def judgeP062 (t : Time) : Row → Gate
  | [expired,pleaded,commonIssue,paid] => factsP062 t expired pleaded commonIssue paid askP062
  | _ => halt .shape
def P062 : Guard := profile axesP062 judgeP062

/-- P063. Одна сумма зачёта уменьшает общий долг и встречное требование, три доступных остатка равны. -/
def factsP063 (t : Time) (active delivered : Nat) (q : Ask) : Gate :=
  let used := min 120 (put (on delivered) active)
  openCase (rule [left 120 used,tie 0 Term.recorded,tie 0 Term.recorded,balance 120 0,balance active 3]) q
def axesP063 : List Row := [[1],[20],[0],[20],[0],[0],[0,60,119,120,125],[0,1]]
def askP063 : Ask := inspectOne 4
def judgeP063 (t : Time) : Row → Gate
  | [active,delivered] => factsP063 t active delivered askP063
  | _ => halt .shape
def P063 : Guard := profile axesP063 judgeP063

/-- P064. Неделимая единица потери допускает оба порядка распределения, общая нагрузка сохраняется. -/
def factsP064 (t : Time) (loss : Nat) (q : Ask) : Gate :=
  let shareAt := fun (n : Nat) => [share (80+n) 2,balance (80+loss) 0,left 40 loss]
  openCase (alternatives (shareAt loss) (shareAt (loss+1))) q
def axesP064 : List Row := [[1],[20],[0],[20],[0],[0],[0,1,10,11,39,40]]
def askP064 : Ask := inspectOne 1
def judgeP064 (t : Time) : Row → Gate
  | [loss] => factsP064 t loss askP064
  | _ => halt .shape
def P064 : Guard := profile axesP064 judgeP064

/-- P065. Полное прекращение включает регресс или согласованную замену. Зачёт изменяет форму исполнения. -/
def factsP065 (t : Time) (amount setoff pact : Nat) (q : Ask) : Gate :=
  let amountUsed := min 120 amount
  let reachedAll := amountUsed == 120
  let ordinary := reachedAll && off pact
  openCase (rule [due reachedAll (1+pact),due ordinary 40,tie 1 Term.recorded,left 120 amountUsed,due (off setoff) amountUsed]) q
def axesP065 : List Row := [[1],[20],[0],[20],[0],[0],[119,120,130],[0,1],[0,1]]
def askP065 : Ask := inspectOne 3
def judgeP065 (t : Time) : Row → Gate
  | [amount,setoff,pact] => factsP065 t amount setoff pact askP065
  | _ => halt .shape
def P065 : Guard := profile axesP065 judgeP065

/-- P066. Требования с общего срока 5 по день 10 сначала устанавливаются отдельно. В режиме первого требования равенство дат сохраняет спор. -/
def factsP066 (t : Time) (a b : Nat) (q : Ask) : Gate :=
  let active := fun n other => between 5 n 10 && !(on t.mode && between 5 other (n-1))
  let one := active a b
  let two := active b a
  openCase (rule [holds (!(one || two)),holds (!two),holds (!one),holds (one && two)]) q
def axesP066 : List Row := [[1],[10],[0],[20],[0],[0,1],[0,4,5,10,11],[0,10]]
def askP066 : Ask := inspectOne 0
def judgeP066 (t : Time) : Row → Gate
  | [a,b] => factsP066 t a b askP066
  | _ => halt .shape
def P066 : Guard := profile axesP066 judgeP066

end Ledger
