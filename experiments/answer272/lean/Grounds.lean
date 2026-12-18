import Conditions

/-! Условия отдельных дел. Буква t обозначает время и трактовку.
Столбцы задаются уравнениями. Принимается полный набор связанных строк. -/
namespace Ledger
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-- P001. Совпадение открывшего лица, магазина и закрытого интервала определяет одно нарушение. -/
def factsP001 (t : Time) (day actor shop : Nat) (q : Ask) : Gate :=
  let breach := actor == 10 && shop == 7 && between 3 day 12
  openCase (rule [holds (!breach),due breach 20]) q
def axesP001 : List Row := [[1],[20],[0],[20],[0],[0],[2,3,12,13],[10,30],[7,8]]
def askP001 : Ask := inspectOne 0
def judgeP001 (t : Time) : Row → Gate
  | [day,actor,shop] => factsP001 t day actor shop askP001
  | _ => halt .shape
def P001 : Guard := wider axesP001 6 (fun x => between 1 x 20) judgeP001

/-- P002. Обе выплаты относятся к одному возврату. Уточнение личности общее для обеих граф. -/
def factsP002 (t : Time) (publication expense finder : Nat) (q : Ask) : Gate :=
  let version := fun (ours : Bool) =>
    let eligible := ours && live t 6
    let a := eligible && on publication
    let b := eligible && on expense
    rule [due a 30,due b 8,due (a || b) 10]
  let identity := if visible t 8 then bit (finder == 10) else 2
  openCase (refineFact identity version) q
def axesP002 : List Row := [[1],[5,6],[0],[6,7,8],[0],[0],[0,1],[0,1],[10,11]]
def askP002 : Ask := inspectTwo 0 1
def judgeP002 (t : Time) : Row → Gate
  | [publication,expense,finder] => factsP002 t publication expense finder askP002
  | _ => halt .shape
def P002 : Guard := profile axesP002 judgeP002

/-- P003. Фаза задаётся видом действия. Для запрета и обязанности меняется полярность одного факта. -/
def factsP003 (t : Time) (situation performed actor deal : Nat) (q : Ask) : Gate :=
  let own := deal == 7 && on performed && actor == 10
  let obliged := decide (situation ≥ 3)
  let respected := own == obliged
  openCase (rule [holds respected,due (!respected) 10,mark (bit (situation != 0) + bit (situation == 2))]) q
def axesP003 : List Row := [[1],[20],[0],[20],[0],[0],[0,1,2,3,4,5],[0,1],[10,11],[7,8]]
def askP003 : Ask := inspectOne 0
def judgeP003 (t : Time) : Row → Gate
  | [situation,performed,actor,deal] => factsP003 t situation performed actor deal askP003
  | _ => halt .shape
def P003 : Guard := profile axesP003 judgeP003

/-- P004. Специальное исключение и нехватка доказательств имеют разные основания остановки выбора срока. -/
def factsP004 (t : Time) (special sale delivery : Nat) (q : Ask) : Gate :=
  let level := if special == 0 then (if on sale then 2 else 3) else if special == 1 then 1 else special+2
  let schedule := if level == 3 then 12 else if level == 2 then 8 else put (level == 1) 5
  let overdue := if schedule == 0 then zero else tie 1 (fun d => .excess delivery d)
  openCase (rule [mark level,mark schedule,overdue]) (if special == 2 then fun _ => .inapplicable else q)
def axesP004 : List Row := [[1],[20],[0],[20],[0],[0],[0,1,2,3],[0,1],[7,9]]
def askP004 : Ask := restrict [(0,[4,5])] (inspectOne 1)
def judgeP004 (t : Time) : Row → Gate
  | [special,sale,delivery] => factsP004 t special sale delivery askP004
  | _ => halt .shape
def P004 : Guard := profile axesP004 judgeP004

/-- P005. Вопрос о применимости отделён от права отказать в части. Для полной передачи возражение о частичности не применяется. -/
def factsP005 (t : Time) (special nature offered custom : Nat) (q : Ask) : Gate :=
  let general := off special && off nature
  let part := general && between 1 offered 99
  openCase (rule [holds general,holds (part && off custom),holds (part && on custom),triggered 2 offered]) q
def axesP005 : List Row := [[1],[20],[0],[20],[0],[0],[0,1],[0,1],[40,99,100],[0,1]]
def askP005 : Ask := inspectOne 0
def judgeP005 (t : Time) : Row → Gate
  | [special,nature,offered,custom] => factsP005 t special nature offered custom askP005
  | _ => halt .shape
def P005 : Guard := profile axesP005 judgeP005

/-- P006. Отсечение общего механизма не доказывает прекращения обязанности вернуть 100. -/
def factsP006 (t : Time) (special nature harm publicHarm receipt : Nat) (q : Ask) : Gate :=
  let route := [special,nature,harm,publicHarm].all off
  let taken := route && on receipt
  openCase (rule [holds route,holds taken,left 100 (put taken 100)]) q
def axesP006 : List Row := [[1],[20],[0],[20],[0],[0],[0,1],[0,1],[0,1],[0,1],[0,1]]
def askP006 : Ask := inspectOne 2
def judgeP006 (t : Time) : Row → Gate
  | [special,nature,harm,publicHarm,receipt] => factsP006 t special nature harm publicHarm receipt askP006
  | _ => halt .shape
def P006 : Guard := profile axesP006 judgeP006

/-- P007. Конкурирующие кредиторы проверяются отдельно. Одинаковые лица дают одну и ту же строку. -/
def factsP007 (t : Time) (other obstacle : Nat) (q : Ask) : Gate :=
  let disputed := other != 20
  let canDeposit := disputed && on obstacle
  let row := fun who => [mark who,holds (!disputed),holds canDeposit,triggered 2 60]
  openCase (alternatives (row 20) (row other)) q
def axesP007 : List Row := [[1],[20],[0],[20],[0],[0],[20,30],[0,1]]
def askP007 : Ask := inspectOne 2
def judgeP007 (t : Time) : Row → Gate
  | [other,obstacle] => factsP007 t other obstacle askP007
  | _ => halt .shape
def P007 : Guard := profile axesP007 judgeP007

/-- P008. Два встречных предмета дают обратные пары сторон. Сумма присуждается лишь по запросу цены. -/
def factsP008 (t : Time) (person target side subject : Nat) (q : Ask) : Gate :=
  let creditor := if off side then 20 else 10
  let debtor := 30 - creditor
  let proper := person == creditor && target == debtor && subject == (if off side then 7 else 80)
  openCase (rule [holds proper,mark creditor,left 30 creditor,due (proper && on side) 80]) q
def axesP008 : List Row := [[1],[20],[0],[20],[0],[0],[10,20],[10,20,30],[0,1],[7,8,80]]
def askP008 : Ask := inspectTwo 1 2
def judgeP008 (t : Time) : Row → Gate
  | [person,target,side,subject] => factsP008 t person target side subject askP008
  | _ => halt .shape
def P008 : Guard := profile axesP008 judgeP008

/-- P009. Обещавший отвечает за получение поручительства, самостоятельный долг третьего лица не выводится. -/
def factsP009 (t : Time) (agreed target wanted : Nat) (q : Ask) : Gate :=
  let fitsAsk := target == 10 && agreed == wanted
  openCase (rule [holds fitsAsk,triggered 0 10,zero]) q
def axesP009 : List Row := [[1],[20],[0],[20],[0],[0],[30,40],[10,30,40],[30,40]]
def askP009 : Ask := inspectOne 2
def judgeP009 (t : Time) : Row → Gate
  | [agreed,target,wanted] => factsP009 t agreed target wanted askP009
  | _ => halt .shape
def P009 : Guard := profile axesP009 judgeP009

/-- P010. До передачи сохраняется вещь. После передачи учитывается лишь доступное средство по доставленному выбору. -/
def factsP010 (t : Time) (defective author remedy arrived : Nat) (q : Ask) : Gate :=
  let chosen := on author && on arrived && between 1 remedy 3
  openCase (choiceRepair (if off defective then 4 else put chosen remedy)) q
def axesP010 : List Row := [[1],[20],[0],[20],[0],[0],[0,1],[0,1],[1,2,3,4],[0,1]]
def askP010 : Ask := inspectOne 2
def judgeP010 (t : Time) : Row → Gate
  | [defective,author,remedy,arrived] => factsP010 t defective author remedy arrived askP010
  | _ => halt .shape
def P010 : Guard := profile axesP010 judgeP010

/-- P011. Первое действующее волеизъявление связывает. Поздний ремонт учитывается при открытом выборе. -/
def factsP011 (t : Time) (notice author initial later : Nat) (q : Ask) : Gate :=
  let effective := on author && on notice && between 1 initial 3
  openCase (choiceRepair (if effective then initial else put (on later) 2)) q
def axesP011 : List Row := [[1],[20],[0],[20],[0],[0],[0,1],[0,1],[1,3,4],[0,1]]
def askP011 : Ask := inspectOne 1
def judgeP011 (t : Time) : Row → Gate
  | [notice,author,initial,later] => factsP011 t notice author initial later askP011
  | _ => halt .shape
def P011 : Guard := profile axesP011 judgeP011

/-- P012. Понуждение к основному исполнению отделено от принятия надлежащей замены. -/
def factsP012 (t : Time) (retry contractor quality actual : Nat) (q : Ask) : Gate :=
  let good := [contractor,quality,actual].all on
  openCase (rule [holds (off retry),holds good,left (put good 30) (put good 8),due good 8]) q
def axesP012 : List Row := [[1],[20],[0],[20],[0],[0],[0,1],[0,1],[0,1],[0,1]]
def askP012 : Ask := inspectOne 0
def judgeP012 (t : Time) : Row → Gate
  | [retry,contractor,quality,actual] => factsP012 t retry contractor quality actual askP012
  | _ => halt .shape
def P012 : Guard := profile axesP012 judgeP012

/-- P013. Отдельное чтение о допустимости приказа. Дневные начисления за 10, 11, 12 прекращаются выполнением. -/
def factsP013 (t : Time) (requested : Nat) (q : Ask) : Gate :=
  let court := on t.mode
  let accrual := [10,11,12].filter (live t)
  openCase (rule [holds (!live t 12),holds court,due (court && on requested) (accrual.length * 3)]) q
def axesP013 : List Row := [[1],[9,10,12,14],[0],[20],[0],[0,1],[0,1]]
def askP013 : Ask := inspectOne 0
def judgeP013 (t : Time) : Row → Gate
  | [requested] => factsP013 t requested askP013
  | _ => halt .shape
def P013 : Guard := profile axesP013 judgeP013

/-- P014. Остаток по расходам входит в общий долг один раз. У дополнительного требования собственный предел. -/
def factsP014 (t : Time) (fee received : Nat) (q : Ask) : Gate :=
  let net := min 15 fee - 4
  openCase (rule [due (on t.mode) 9,left (min fee 15) 4,left net received,usedUp 2 4,tie 2 (fun x => .recorded (x+8))]) q
def axesP014 : List Row := [[1],[14],[0],[14],[0],[0,1],[13,14,15,18],[6,8]]
def askP014 : Ask := inspectOne 4
def judgeP014 (t : Time) : Row → Gate
  | [fee,received] => factsP014 t fee received askP014
  | _ => halt .shape
def P014 : Guard := profile axesP014 judgeP014

end Ledger
