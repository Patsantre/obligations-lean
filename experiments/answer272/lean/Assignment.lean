import Conditions

/-! Условия отдельных дел. Буква t обозначает время и трактовку.
Столбцы задаются уравнениями. Принимается полный набор связанных строк. -/
namespace Ledger
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-- P163. Наследование и договор сравниваются в разных сценариях. Получение непогашенного права в день 5 зависит от принятия и, для договора, подписи. -/
def factsP163 (t : Time) (sign accepted paid : Nat) (q : Ask) : Gate :=
  let byStatute := live t 5 && on accepted && before paid 100
  let holder := fun moved => mark (3 + put moved 3)
  openCase (rule [holder (byStatute && on sign),holder byStatute,left 100 paid,fun r => .state (r.get? 0 == r.get? 1)]) q
def axesP163 : List Row := [[1],[4,5],[0],[10],[0],[0],[0,1],[0,1],[0,30,100]]
def askP163 : Ask := inspectOne 1
def judgeP163 (t : Time) : Row → Gate
  | [sign,accepted,paid] => factsP163 t sign accepted paid askP163
  | _ => halt .shape
def P163 : Guard := profile axesP163 judgeP163

/-- P164. Согласие оценивается на день сделки. Договорное нарушение и препятствие переходу независимы. -/
def factsP164 (t : Time) (ban consent law paid : Nat) (q : Ask) : Gate :=
  let breach := on ban && !between 1 consent 5
  openCase (rule [mark (3+put (off law) 3),left 100 paid,holds breach,holds (!breach && off law)]) q
def axesP164 : List Row := [[1],[8],[0],[8],[0],[0],[0,1],[0,5,6],[0,1],[0,30]]
def askP164 : Ask := inspectOne 2
def judgeP164 (t : Time) : Row → Gate
  | [ban,consent,law,paid] => factsP164 t ban consent law paid askP164
  | _ => halt .shape
def P164 : Guard := profile axesP164 judgeP164

/-- P165. Титул меняет сделка. Для платежа значима последняя полученная инструкция. Пропуск первого звена оставляет вопрос доказательств. -/
def factsP165 (t : Time) (initial finalDay : Nat) (q : Ask) : Gate :=
  let a := live t initial
  let b := live t finalDay
  openCase (rule [mark (if b then 3 else 1+bit a),holds (b && !a),mark 3,mark 10000]) q
def axesP165 : List Row := [[1],[7,9,10],[0],[12],[0],[0],[8,11],[8,10,11]]
def askP165 : Ask := inspectOne 0
def judgeP165 (t : Time) : Row → Gate
  | [initial,finalDay] => factsP165 t initial finalDay askP165
  | _ => halt .shape
def P165 : Guard := profile axesP165 judgeP165

/-- P166. Применимость нормы для граждан и отдельного позднего режима различается. Учитываются две базы и оба аванса. -/
def factsP166 (t : Time) (actual old newPaid citizen : Nat) (q : Ask) : Gate :=
  let basis := if on citizen then 1 else 2*t.mode
  let applicable := basis != 0
  let item := put applicable (60+(actual-40))
  let net := put applicable (80+actual-(20+40))
  let advance := put applicable (old + newPaid)
  let doc := rule [mark basis,left item advance,left net advance,over advance item,over advance net]
  openCase doc (if applicable then q else fun _ => .inapplicable)
def axesP166 : List Row := [[1],[10],[0],[10],[0],[0,1],[10,40,45],[10,40],[5,30],[0,1]]
def askP166 : Ask := restrict [(0,[0])] (inspectOne 2)
def judgeP166 (t : Time) : Row → Gate
  | [actual,old,newPaid,citizen] => factsP166 t actual old newPaid citizen askP166
  | _ => halt .shape
def P166 : Guard := profile axesP166 judgeP166

/-- P167. Сначала идентичность обязательства и наличие остатка, затем личность права. Нет перехода и нет долга различаются. -/
def factsP167 (t : Time) (classN paid key : Nat) (q : Ask) : Gate :=
  let why := if off key then 4 else if paid == 100 then 3 else 1+bit (classN != 0)
  openCase (rule [mark why,tie 0 (fun x => .recorded (3+put (on x) 3)),left 100 paid]) q
def axesP167 : List Row := [[1],[5],[0],[5],[0],[0],[0,1,2,3],[20,100],[0,1]]
def askP167 : Ask := inspectOne 1
def judgeP167 (t : Time) : Row → Gate
  | [classN,paid,key] => factsP167 t classN paid key askP167
  | _ => halt .shape
def P167 : Guard := profile axesP167 judgeP167

/-- P168. Передача части требует наличия непереданного остатка. Пять фактов оставляют делимость, трудность и титул невыясненными. Дополнительные доказательства рассматриваются отдельно. -/
def factsP168 (t : Time) (cash consent paid clause ban : Nat) (q : Ask) : Gate :=
  portions cash consent paid clause ban 0 0 0 q
def axesP168 : List Row := [[1],[5],[0],[5],[0],[0],[0,1],[0,1],[0,20,80,100],[0,1],[0,1]]
def askP168 : Ask := restrict [(0,[2,3,4]),(0,[5])] (inspectTwo 1 2)
def judgeP168 (t : Time) : Row → Gate
  | [cash,consent,paid,clause,ban] => factsP168 t cash consent paid clause ban askP168
  | _ => halt .shape
def P168 : Guard := profile axesP168 judgeP168

/-- P169. Доля ограничена единицей. Неделимое в выбранной точности не округляется, некорректная дробь неприменима. -/
def factsP169 (t : Time) (paid num den : Nat) (q : Ask) : Gate :=
  let sound := den != 0 && atMost num den
  let size := 100-paid
  let determinate := sound && (size*num)%den == 0
  let code := if sound then 2-bit determinate else 3
  let doc := rule [mark code,share (put determinate (size*num)) den,balance (put determinate size) 1,left 100 paid]
  openCase doc (if sound then q else fun _ => .inapplicable)
def axesP169 : List Row := [[1],[5],[0],[5],[0],[0],[88,90,91],[0,1,2,4],[0,2,3]]
def askP169 : Ask := restrict [(0,[2,3])] (inspectOne 2)
def judgeP169 (t : Time) : Row → Gate
  | [paid,num,den] => factsP169 t paid num den askP169
  | _ => halt .shape
def P169 : Guard := profile axesP169 judgeP169

/-- P170. Согласие снимает спор о трудности, но не подменяет делимость. При споре о титуле расчёт долей открыт. -/
def factsP170 (t : Time) (cash divisible hard consent : Nat) (q : Ask) : Gate :=
  let must := off cash && on divisible && off consent
  let gap := if off cash && divisible == 2 then 2 else if must && hard > 0 then 5-hard else 1
  let moved := on gap && (on cash || on divisible)
  openCase (rule [mark gap,due moved 4,balance (put (on gap) 12) 1]) q
def axesP170 : List Row := [[1],[5],[0],[5],[0],[0],[0,1],[0,1,2],[0,1,2],[0,1]]
def askP170 : Ask := restrict [(0,[2,3,4])] (inspectOne 1)
def judgeP170 (t : Time) : Row → Gate
  | [cash,divisible,hard,consent] => factsP170 t cash divisible hard consent askP170
  | _ => halt .shape
def P170 : Guard := profile axesP170 judgeP170

/-- P171. Фиксирована строгая граница дня 10. Сообщение постороннего не меняет дату отсечения. Долг возникает в день основания. -/
def factsP171 (t : Time) (who ground message : Nat) (q : Ask) : Gate :=
  let addressed := on message && (who == 20 || who == 30)
  openCase (settlement true true (!addressed || before ground 10) 10 60 40 50) q
def axesP171 : List Row := [[1],[20],[0],[20],[0],[0],[20,30,40],[9,10,11],[0,1]]
def askP171 : Ask := inspectOne 4
def judgeP171 (t : Time) : Row → Gate
  | [who,ground,message] => factsP171 t who ground message askP171
  | _ => halt .shape
def P171 : Guard := profile axesP171 judgeP171

/-- P172. Вручение меняет адресата. Отдельно проверяются полномочие и наступление срока ожидания подтверждения. -/
def factsP172 (t : Time) (arrived old proof : Nat) (q : Ask) : Gate :=
  let stage := live t 9 && on arrived
  let missing := stage && off old && !(on proof && live t 10)
  openCase (rule [mark (2+bit stage),holds missing,holds (missing && live t 11),pay 0 1]) q
def axesP172 : List Row := [[1],[8,9,10,11],[0],[12],[0],[0],[0,1],[0,1],[0,1]]
def askP172 : Ask := inspectOne 0
def judgeP172 (t : Time) : Row → Gate
  | [arrived,old,proof] => factsP172 t arrived old proof askP172
  | _ => halt .shape
def P172 : Guard := profile axesP172 judgeP172

/-- P173. Для звена на дату перехода учитывается первый платёж. Документ и сведения снимаются с учёта только по надлежащей передаче. -/
def factsP173 (t : Time) (defect replacement early late : Nat) (q : Ask) : Gate :=
  let info := !live t 9
  let doc := !(off defect && live t 10 || on replacement && live t 12)
  openCase (rule [left 10000 early,pay 0 (put (live t 11) late),unit,mark (bit info + bit doc),mark (put info 2 + bit doc)]) q
def axesP173 : List Row := [[1],[8,11,12],[0],[12],[0],[0],[0,1,2,3,4,5],[0,1],[0,2000],[0,8000]]
def askP173 : Ask := inspectOne 3
def judgeP173 (t : Time) : Row → Gate
  | [defect,replacement,early,late] => factsP173 t defect replacement early late askP173
  | _ => halt .shape
def P173 : Guard := profile axesP173 judgeP173

/-- P174. Проверяются оба основания по первому сообщению с учётом момента. Неопределённость разумного срока поздней редакции сохранена. -/
def factsP174 (t : Time) (day slot : Nat) (q : Ask) : Gate :=
  let eligible := fun i => before 8 day || (day == 8 && atMost i slot)
  let decision := fun i => due (eligible i) (1+t.mode)
  openCase (rule [decision 0,decision 1,fun r => .state (r.get? 0 != r.get? 1),least 10 day]) q
def axesP174 : List Row := [[1],[12],[0],[12],[0],[0,1],[7,8,9,11],[0,1]]
def askP174 : Ask := inspectOne 2
def judgeP174 (t : Time) : Row → Gate
  | [day,slot] => factsP174 t day slot askP174
  | _ => halt .shape
def P174 : Guard := profile axesP174 judgeP174

/-- P175. Исключение при отсутствии умысла относится к добавленной норме. Несовпадение вреда известно до выписки, номер долга и размер видны с дня 6. Размер ограничен остатком после уплаты потерпевшему. -/
def factsP175 (t : Time) (excluded intent same key paid : Nat) (q : Ask) : Gate :=
  let known := visible t 6 || off same || (on excluded && off intent)
  let link := on same && on key
  let moved := known && link && (off excluded || on intent)
  openCase (rule [mark (bit moved + put (!known) 2),least 80 (put moved paid),balance (put known 80) 1,mark 20]) q
def axesP175 : List Row := [[1],[5],[0],[5,6],[0],[0],[0,1],[0,1],[0,1],[1,8],[60,90]]
def askP175 : Ask := restrict [(0,[2])] (inspectOne 1)
def judgeP175 (t : Time) : Row → Gate
  | [excluded,intent,same,key,paid] => factsP175 t excluded intent same key paid askP175
  | _ => halt .shape
def P175 : Guard := profile axesP175 judgeP175

/-- P176. Специальная норма меняет только соответствующее правило. Состоявшийся платёж уменьшает остаток в любом режиме. -/
def factsP176 (t : Time) (target replaceLaw paid : Nat) (q : Ask) : Gate :=
  let stage := fun i other => mark (if target == i then 2+replaceLaw else other)
  openCase (rule [stage 1 0,stage 2 0,stage 3 0,stage 4 1,due (target != 4) paid,left 100 paid,holds (target == 4 && on replaceLaw)]) q
def axesP176 : List Row := [[1],[7],[0],[7],[0],[0],[0,1,2,3,4],[0,1],[10,20]]
def askP176 : Ask := restrict [(6,[1,9])] (inspectOne 4)
def judgeP176 (t : Time) : Row → Gate
  | [target,replaceLaw,paid] => factsP176 t target replaceLaw paid askP176
  | _ => halt .shape
def P176 : Guard := profile axesP176 judgeP176

/-- P177. Условие о запрете денежной уступки и необходимость специального согласия имеют разные последствия. При непереходе нет встречности. -/
def factsP177 (t : Time) (law special clause consent : Nat) (q : Ask) : Gate :=
  let title := off law && (off special || on consent)
  let proper := title && (off clause || on consent)
  openCase (settlement proper title title 10 60 40 50) q
def axesP177 : List Row := [[1],[20],[0],[20],[0],[0],[0,1],[0,1],[0,1],[0,1]]
def askP177 : Ask := inspectOne 4
def judgeP177 (t : Time) : Row → Gate
  | [law,special,clause,consent] => factsP177 t law special clause consent askP177
  | _ => halt .shape
def P177 : Guard := profile axesP177 judgeP177

/-- P178. Пропуск согласия на день сделки и текущее отсутствие различаются. Условие договора без существенности имеет собственное последствие. -/
def factsP178 (t : Time) (identity consent knows : Nat) (q : Ask) : Gate :=
  let needed := on identity
  let gap := !between 1 consent 5
  let now := needed && off consent
  let known := identity != 3 || !gap
  openCase (rule [holds (needed && gap),holds now,holds (identity == 2 && gap),due known (1+bit (now && on knows)),due known 6]) q
def axesP178 : List Row := [[1],[7],[0],[8],[0],[0],[0,1,2,3],[0,5,6],[0,1]]
def askP178 : Ask := restrict [(3,[0])] (inspectOne 2)
def judgeP178 (t : Time) : Row → Gate
  | [identity,consent,knows] => factsP178 t identity consent knows askP178
  | _ => halt .shape
def P178 : Guard := profile axesP178 judgeP178

end Ledger
