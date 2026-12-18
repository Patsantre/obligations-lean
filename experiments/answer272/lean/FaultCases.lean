import Conditions

/-! Условия отдельных дел. Буква t обозначает время и трактовку.
Столбцы задаются уравнениями. Принимается полный набор связанных строк. -/
namespace Ledger
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-- P229. При отсутствии требования проверяется только специальное основание в его периоде и в пределах главного долга. -/
def factsP229 (t : Time) (special quantity proved : Nat) (q : Ask) : Gate :=
  let openN := on special && on proved && between 12 t.cut 17
  openCase (rule [mark 100,least 100 (put openN quantity),zero,diff 1 2,positive 3]) q
def axesP229 : List Row := [[1],[11,12,17],[0],[31],[0],[0],[0,1],[0,70,130],[0,1]]
def askP229 : Ask := inspectOne 3
def judgeP229 (t : Time) : Row → Gate
  | [special,quantity,proved] => factsP229 t special quantity proved askP229
  | _ => halt .shape
def P229 : Guard := profile axesP229 judgeP229

/-- P230. Законный предел сохраняется самостоятельно. Лишь более узкий договорный предел мог быть применён и исключается при умысле. -/
def factsP230 (t : Time) (law contract cost intent : Nat) (q : Ask) : Gate :=
  let acts := off intent && before contract law
  let stateN := if atMost law contract then 2 else if acts then 1 else 4
  openCase (rule [mark stateN,mark cost,usedUp 1 (if acts then contract else law),positive 2]) q
def axesP230 : List Row := [[1],[6],[0],[6],[0],[0],[50,80],[0,60,80],[40,100],[0,1]]
def askP230 : Ask := inspectOne 2
def judgeP230 (t : Time) : Row → Gate
  | [law,contract,cost,intent] => factsP230 t law contract cost intent askP230
  | _ => halt .shape
def P230 : Guard := wider axesP230 7 (fun _ => true) judgeP230

/-- P231. Защита одной из двух категорий требует законной меры и предварительности соглашения. Точное совпадение не образует предварительность. -/
def factsP231 (t : Time) (adhesion consumer statute day : Nat) (q : Ask) : Gate :=
  let protectedN := (on adhesion || on consumer) && on statute && before day 4
  openCase (rule [mark (1+put protectedN 2),mark 100,usedUp 1 (if protectedN then 80 else 30),positive 2]) q
def axesP231 : List Row := [[1],[6],[0],[6],[0],[0],[0,1],[0,1],[0,1],[1,4,5]]
def askP231 : Ask := inspectOne 2
def judgeP231 (t : Time) : Row → Gate
  | [adhesion,consumer,statute,day] => factsP231 t adhesion consumer statute day askP231
  | _ => halt .shape
def P231 : Guard := profile axesP231 judgeP231

/-- P232. До окончания исследования отрицание любого необходимого признака уже определяет исход. Пробел не заменяется отказом. -/
def factsP232 (t : Time) (care measures : Nat) (q : Ask) : Gate :=
  let fault := off care || off measures
  let gap := !fault && (care == 2 || measures == 2)
  openCase (rule [mark (1+bit fault+put gap 2),due fault 90,pay 0 1]) q
def axesP232 : List Row := [[1],[4],[0],[5],[0],[0],[0,1,2],[0,1,2]]
def askP232 : Ask := restrict [(0,[3])] (inspectOne 1)
def judgeP232 (t : Time) : Row → Gate
  | [care,measures] => factsP232 t care measures askP232
  | _ => halt .shape
def P232 : Guard := profile axesP232 judgeP232

/-- P233. В зачёт идут только поступления к моменту закрытия, включая границу. Неполнота до и после закрытия имеет разные последствия. -/
def factsP233 (t : Time) (arrival close : Nat) (q : Ask) : Gate :=
  let established := between 1 arrival (min close t.seen)
  let liable := !established && visible t close
  let openN := !established && !liable
  openCase (rule [mark (1+put openN 2+put liable 3),due liable 90,mark (bit liable+put openN 2)]) q
def axesP233 : List Row := [[1],[4],[0],[4,5,6],[0],[0],[0,4,5,6],[5,6]]
def askP233 : Ask := restrict [(0,[3])] (inspectOne 1)
def judgeP233 (t : Time) : Row → Gate
  | [arrival,close] => factsP233 t arrival close askP233
  | _ => halt .shape
def P233 : Guard := profile axesP233 judgeP233

/-- P234. Для освобождения по внешней причине требуется активное препятствие. Заботливость сама по себе решает вопрос только в обычном режиме. -/
def factsP234 (t : Time) (business cause untilDay : Nat) (q : Ask) : Gate :=
  let force := on cause && before 4 untilDay
  let risk := on business && !force
  let charged := risk && visible t 6
  let pending := risk && !charged
  openCase (rule [mark (1+put force 5+put charged 4+put pending 2),due charged 90,mark (bit charged+put pending 2)]) q
def axesP234 : List Row := [[1],[4],[0],[5,6],[0],[0],[0,1],[0,1,2],[4,5]]
def askP234 : Ask := restrict [(0,[3])] (inspectOne 1)
def judgeP234 (t : Time) : Row → Gate
  | [business,cause,untilDay] => factsP234 t business cause untilDay askP234
  | _ => halt .shape
def P234 : Guard := profile axesP234 judgeP234

/-- P235. Доказательство отсутствия умысла и установленный умысел образуют конфликт доказательств. Нулевой предел сам по себе допустим. -/
def factsP235 (t : Time) (grade negative cap : Nat) (q : Ask) : Gate :=
  let excludes := on negative || grade == 2
  let contradiction := on grade && excludes
  let tag := if contradiction then 4 else if on grade then 1 else if excludes then 2 else 3
  let doc := rule [mark tag,least (put (!contradiction) 90) (if excludes then cap else 90),holds contradiction]
  openCase doc (if contradiction then fun _ => .conflict else q)
def axesP235 : List Row := [[1],[4],[0],[6],[0],[0],[0,1,2],[0,1],[0,30,100]]
def askP235 : Ask := restrict [(0,[4])] (inspectOne 1)
def judgeP235 (t : Time) : Row → Gate
  | [grade,negative,cap] => factsP235 t grade negative cap askP235
  | _ => halt .shape
def P235 : Guard := profile axesP235 judgeP235

/-- P236. Роль, связь с исполнением и причинность требуются вместе. При отрицании одного признака неустранённый пробел в другом не решает вопрос. -/
def factsP236 (t : Time) (employee performance cause : Nat) (q : Ask) : Gate :=
  let proved := on employee && on performance && on cause
  let ruledOut := off employee || off performance || off cause
  openCase (rule [mark (if proved then 10 else put (!ruledOut) 4),due proved 40,zero]) q
def axesP236 : List Row := [[1],[5],[0],[5],[0],[0],[0,1,2],[0,1,2],[0,1,2]]
def askP236 : Ask := restrict [(0,[4,5])] (inspectOne 1)
def judgeP236 (t : Time) : Row → Gate
  | [employee,performance,cause] => factsP236 t employee performance cause askP236
  | _ => halt .shape
def P236 : Guard := profile axesP236 judgeP236

/-- P237. Поручение и инициатива задают разные основания. Пробел в фактах и пробел в специальном правиле различены. -/
def factsP237 (t : Time) (how law defect : Nat) (q : Ask) : Gate :=
  let debtor := how != 0 && off law
  let worker := (off how && on defect) || (how != 0 && on law)
  let uncertain := if off how then put (defect == 2) 4 else put (law == 2) 5
  openCase (rule [mark (put debtor 10 + put worker 30 + uncertain),due debtor 40,due worker 40]) q
def axesP237 : List Row := [[1],[5],[0],[5],[0],[0],[0,1,2],[0,1,2],[0,1,2]]
def askP237 : Ask := restrict [(0,[4,5])] (inspectOne 2)
def judgeP237 (t : Time) : Row → Gate
  | [how,law,defect] => factsP237 t how law defect askP237
  | _ => halt .shape
def P237 : Guard := profile axesP237 judgeP237

/-- P238. Совместимость суммы требует учёта уже исключённой части и обязательного снижения при общем вкладе. -/
def factsP238 (t : Time) (prior order reason : Nat) (q : Ask) : Gate :=
  let known := visible t 5
  let clash := known && (100 < prior+order || (on reason && order == 100))
  let established := known && !clash
  let doc := rule [mark reason,mark (bit (!known) + put clash 2),left (put established 100) (prior+order),due established order]
  openCase doc (if clash then fun _ => .conflict else q)
def axesP238 : List Row := [[1],[4],[0],[4,7],[0],[0],[0,20,40,41],[60,100],[1,2]]
def askP238 : Ask := restrict [(1,[1,2])] (inspectOne 3)
def judgeP238 (t : Time) : Row → Gate
  | [prior,order,reason] => factsP238 t prior order reason askP238
  | _ => halt .shape
def P238 : Guard := profile axesP238 judgeP238

/-- P239. Отсутствие ответственности проверяется до снижения. При установленном общем вкладе сохранение полной суммы несовместимо с исходным основанием. -/
def factsP239 (t : Time) (business care order paid : Nat) (q : Ask) : Gate :=
  let liable := on business || off care
  let clash := liable && order == 100
  let doc := rule [holds clash,left (put liable 100) order,left (put (liable && !clash) order) paid,positive 2]
  openCase doc (if clash then fun _ => .conflict else q)
def axesP239 : List Row := [[1],[7],[0],[7],[0],[0],[0,1],[0,1],[50,70,100],[10,70]]
def askP239 : Ask := restrict [(0,[1])] (inspectOne 2)
def judgeP239 (t : Time) : Row → Gate
  | [business,care,order,paid] => factsP239 t business care order paid askP239
  | _ => halt .shape
def P239 : Guard := profile axesP239 judgeP239

/-- P240. Поэлементная просрочка и полное основание данной статьи различны. Причинность меняет сумму самостоятельно. -/
def factsP240 (t : Time) (blocked day offset cause : Nat) (q : Ask) : Gate :=
  let late := min (2-offset) (if before day 3 then 2-blocked else 2)
  let complete := atMost (2-offset) late
  openCase (rule [mark late,holds complete,due (complete && on cause) 40]) q
def axesP240 : List Row := [[1],[8],[0],[10],[0],[0],[1,2],[2,3],[0,1],[0,1]]
def askP240 : Ask := inspectOne 1
def judgeP240 (t : Time) : Row → Gate
  | [blocked,day,offset,cause] => factsP240 t blocked day offset cause askP240
  | _ => halt .shape
def P240 : Guard := profile axesP240 judgeP240

end Ledger
