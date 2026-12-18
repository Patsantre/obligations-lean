import Conditions

/-! Условия отдельных дел. Буква t обозначает время и трактовку.
Столбцы задаются уравнениями. Принимается полный набор связанных строк. -/
namespace Ledger
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-- P155. Разрешение специального закона проверяется отдельно. В ветви спора о возврате нет установленного направления. -/
def factsP155 (t : Time) (law payer dispute : Nat) (q : Ask) : Gate :=
  let allowed := on law
  let kind := if allowed then 2 else 3 + bit (law == 2)
  let destination := if on payer then 1 else if on dispute then 4 else 2
  let dest := put allowed destination + put (off law) 3
  let read := if off law then fun _ => View.inapplicable else restrict [(2,[4])] q
  openCase (rule [mark kind,due allowed 2,mark dest]) read
def axesP155 : List Row := [[1],[1],[0],[1],[0],[0],[0,1,2],[0,1],[0,1]]
def askP155 : Ask := restrict [(0,[3,4])] (inspectOne 2)
def judgeP155 (t : Time) : Row → Gate
  | [law,payer,dispute] => factsP155 t law payer dispute askP155
  | _ => halt .shape
def P155 : Guard := profile axesP155 judgeP155

/-- P156. Задержка оставляет договор действующим. Без распределения начатого исполнения вывод о возврате не разрешён. -/
def factsP156 (t : Time) (cause started : Nat) (q : Ask) : Gate :=
  let pending := cause == 2
  let settled := !pending && off started
  let statusN := if pending then 2 else if settled then 1 else 2+started
  let sanction := settled && cause > 2
  let doc := rule [mark statusN,due (settled && cause != 3) 50,due (settled && cause == 3) 50,due (settled && cause == 4) 50,due sanction (80-50)]
  openCase doc (if pending then fun _ => .inapplicable else restrict [(0,[3,4])] q)
def axesP156 : List Row := [[1],[3],[0],[3],[0],[0],[0,1,2,3,4],[0,1,2]]
def askP156 : Ask := restrict [(0,[2,3,4])] (inspectOne 1)
def judgeP156 (t : Time) : Row → Gate
  | [cause,started] => factsP156 t cause started askP156
  | _ => halt .shape
def P156 : Guard := profile axesP156 judgeP156

/-- P157. F14. Зачёт всей суммы задатка и зачёт присуждённой санкции сосуществуют. При отсутствии выбора нужен одинаковый остаток в обеих версиях. -/
def factsP157 (t : Time) (giver loss absence : Nat) (q : Ask) : Gate :=
  let penalty := if on absence then 25 else 50
  let basis := if t.mode == 2 then penalty else 50
  let invariant := (loss-50) == (loss-penalty)
  let certain := t.mode != 0 || invariant
  let withheld := put (on giver) penalty
  openCase (rule [left 50 withheld,mark withheld,balance penalty 1,holds certain,left (put certain loss) basis,tie 4 (fun x => .recorded (x + put certain penalty))]) q
def axesP157 : List Row := [[1],[3],[0],[3],[0],[0,1,2],[0,1],[20,80],[0,1]]
def askP157 : Ask := restrict [(3,[0])] (inspectOne 5)
def judgeP157 (t : Time) : Row → Gate
  | [giver,loss,absence] => factsP157 t giver loss absence askP157
  | _ => halt .shape
def P157 : Guard := profile axesP157 judgeP157

/-- P158. Тождество валюты, вносителя и основания требуется одновременно. Исчерпание долга освобождает остаток обеспечения. -/
def factsP158 (t : Time) (currency party event : Nat) (q : Ask) : Gate :=
  let applies := on currency && party == 2 && event == 5 && live t 3
  let free := live t 4 || applies
  openCase (rule [due (!free) 10,due applies 8,balance 8 1,sumLeft 10 0 1]) q
def axesP158 : List Row := [[1],[2,3,4],[0],[4],[0],[0],[1,2],[2,7],[5,8]]
def askP158 : Ask := inspectOne 2
def judgeP158 (t : Time) : Row → Gate
  | [currency,party,event] => factsP158 t currency party event askP158
  | _ => halt .shape
def P158 : Guard := profile axesP158 judgeP158

/-- P159. Списание, возникший долг возврата и фактический возврат относятся к разным моментам. -/
def factsP159 (t : Time) (event repaid : Nat) (q : Ask) : Gate :=
  let used := event == 5 && live t 3
  let closed := used || live t 4
  let paid := put (live t 5) repaid
  openCase (rule [due (!closed) 10,left (put closed 10) (paid + put used 8),mark paid,due used 8,holds closed]) q
def axesP159 : List Row := [[1],[3,4,5],[0],[5],[0],[0],[5,6],[0,2]]
def askP159 : Ask := inspectOne 1
def judgeP159 (t : Time) : Row → Gate
  | [event,repaid] => factsP159 t event repaid askP159
  | _ => halt .shape
def P159 : Guard := wider axesP159 7 (fun x => between 0 x 2) judgeP159

/-- P160. Два порядка потребления одного фонда по 10 проверяются совместно. Остаток добавляется к возврату только при погашении всех восьми. -/
def factsP160 (t : Time) (release draw : Nat) (q : Ask) : Gate :=
  let second := fun amount => tie 0 (fun x => .bound amount (10-x))
  openCase (rule [least release 10,second draw,least draw 10,tie 2 (fun x => .bound release (10-x)),fun r => .state (r.get? 0 == r.get? 3 && r.get? 1 == r.get? 2),sumLeft 10 0 1,fun r => .recorded (r.getD 0 0 + put (r.get? 1 == some 8) (r.getD 5 0))]) q
def axesP160 : List Row := [[1],[3],[0],[3],[0],[0],[0,2,6,12],[0,4,5,8]]
def askP160 : Ask := inspectOne 6
def judgeP160 (t : Time) : Row → Gate
  | [release,draw] => factsP160 t release draw askP160
  | _ => halt .shape
def P160 : Guard := profile axesP160 judgeP160

/-- P161. Дневная ставка на постоянный фонд применяется со второго дня только по условию. Излишек и долг проверяются раздельно. -/
def factsP161 (t : Time) (clause paid : Nat) (q : Ask) : Gate :=
  let days := put (on clause) (t.cut-1)
  openCase (rule [share (3650*1000*days) (365*10000),due (live t 2) paid,diff 0 1,diff 1 0]) q
def axesP161 : List Row := [[1],[1,2,3],[0],[3],[0],[0],[0,1],[0,1]]
def askP161 : Ask := inspectOne 2
def judgeP161 (t : Time) : Row → Gate
  | [clause,paid] => factsP161 t clause paid askP161
  | _ => halt .shape
def P161 : Guard := profile axesP161 judgeP161

/-- P162. Индивидуальная вещь вне режима. Однородность требует вида, выпуска и обязательства передачи. -/
def factsP162 (t : Time) (asset issue other delivery : Nat) (q : Ask) : Gate :=
  let suitable := asset == 1 || asset == 2
  let same := suitable && on delivery && issue == other
  let doc := rule [holds suitable,due same 8,balance (put suitable 10) 1,balance (put suitable 8) 1]
  openCase doc (if !suitable then fun _ => .inapplicable else q)
def axesP162 : List Row := [[1],[4],[0],[4],[0],[0],[1,2,3],[1,2],[1,2],[0,1]]
def askP162 : Ask := restrict [(0,[0])] (inspectOne 3)
def judgeP162 (t : Time) : Row → Gate
  | [asset,issue,other,delivery] => factsP162 t asset issue other delivery askP162
  | _ => halt .shape
def P162 : Guard := profile axesP162 judgeP162

end Ledger
