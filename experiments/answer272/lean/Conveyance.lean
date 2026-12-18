import Conditions

/-! Условия отдельных дел. Буква t обозначает время и трактовку.
Столбцы задаются уравнениями. Принимается полный набор связанных строк. -/
namespace Ledger
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-- P179. Умысел и обычное знание различаются. Решение применимо только к конкретному нарушению и совместному умыслу. -/
def factsP179 (t : Time) (knows harm judgment consent : Nat) (q : Ask) : Gate :=
  let violation := off consent
  let disputed := violation && on harm
  let invalid := on judgment && disputed
  let doc := rule [holds violation,mark (1 + put disputed 4 + bit invalid),mark (3+put (!invalid) 3),due (!invalid) 100]
  if on judgment && !disputed then halt .detached else openCase doc q
def axesP179 : List Row := [[1],[7],[0],[8],[0],[0],[0,1],[0,1],[0,1],[0,1]]
def askP179 : Ask := inspectOne 3
def judgeP179 (t : Time) : Row → Gate
  | [knows,harm,judgment,consent] => factsP179 t knows harm judgment consent askP179
  | _ => halt .shape
def P179 : Guard := profile axesP179 judgeP179

/-- P180. Аванс должен быть получен ранее даты перехода. Знание и редакция влияют на риск оспаривания при неденежном требовании. -/
def factsP180 (t : Time) (cash knows old buyer day : Nat) (q : Ask) : Gate :=
  let advanced := old+buyer+put (between 1 day 4) 5
  let specific := off cash && on knows
  openCase (rule [left 20 advanced,positive 0,tie 1 (fun x => .recorded (1+put (specific && on x) (2+t.mode))),mark 6]) q
def axesP180 : List Row := [[1],[7],[0],[8],[0],[0,1],[0,1],[0,1],[10,20],[5,10],[0,4,5,6]]
def askP180 : Ask := inspectOne 1
def judgeP180 (t : Time) : Row → Gate
  | [cash,knows,old,buyer,day] => factsP180 t cash knows old buyer day askP180
  | _ => halt .shape
def P180 : Guard := profile axesP180 judgeP180

/-- P181. Голоса 7 и 8 проверяются по отдельности в обе даты. Соглашение меняет состав лиц. -/
def factsP181 (t : Time) (waiver day sevenOrEight : Nat) (q : Ask) : Gate :=
  let missing := off waiver && off sevenOrEight
  let now := before 8 day
  openCase (rule [holds (before 5 day),holds missing,holds now,tie 1 Term.recorded,mark (1 + bit (now || missing)),mark 6]) q
def axesP181 : List Row := [[1],[7],[0],[8],[0],[0],[0,1],[5,6,9],[0,1]]
def askP181 : Ask := inspectOne 4
def judgeP181 (t : Time) : Row → Gate
  | [waiver,day,sevenOrEight] => factsP181 t waiver day sevenOrEight askP181
  | _ => halt .shape
def P181 : Guard := profile axesP181 judgeP181

/-- P182. Дата описания предшествует подтверждению или совпадает с ним. Будущее право, отсутствие сведений и чужая запись имеют разные эффекты. -/
def factsP182 (t : Time) (fixedDay knownDay ref : Nat) (q : Ask) : Gate :=
  let existsNow := live t 7
  let seen := visible t knownDay && atMost fixedDay 7
  let eligible := seen && existsNow
  let passed := eligible && ref == 3
  let reason := if !existsNow then 4 else if !seen then 2 else if passed then 1 else 3
  let doc := rule [mark reason,due eligible (4+put passed 2),due passed 100,due passed 7]
  if before knownDay fixedDay then halt .impossible else openCase doc (if existsNow then q else fun _ => .inapplicable)
def axesP182 : List Row := [[1],[6,7],[0],[8,10,11],[0],[0],[6,7,8],[7,10],[3,8]]
def askP182 : Ask := restrict [(0,[2,4])] (inspectOne 2)
def judgeP182 (t : Time) : Row → Gate
  | [fixedDay,knownDay,ref] => factsP182 t fixedDay knownDay ref askP182
  | _ => halt .shape
def P182 : Guard := profile axesP182 judgeP182

/-- P183. Последующая уступка не действует прежде приобретения. Два последовательных перехода возможны в один день при наличии остатка. -/
def factsP183 (t : Time) (start paid : Nat) (q : Ask) : Gate :=
  let a := live t 5 && before paid 100
  let b := a && live t start
  let stages := bit a + bit b
  openCase (rule [mark (3*(stages+1)),due b (max start 5),left 100 paid,mark stages]) q
def axesP183 : List Row := [[1],[4,5,7],[0],[10],[0],[0],[4,5,7],[20,60,100]]
def askP183 : Ask := restrict [(1,[0])] (inspectOne 1)
def judgeP183 (t : Time) : Row → Gate
  | [start,paid] => factsP183 t start paid askP183
  | _ => halt .shape
def P183 : Guard := profile axesP183 judgeP183

/-- P184. Минимальная форма должна удовлетворять трём требованиям. До дня 7 отсутствие доказанной формы само по себе не доказывает нарушение. -/
def factsP184 (t : Time) (source law terms actual : Nat) (q : Ask) : Gate :=
  let demand := max (max source law) terms
  let visibleForm := put (visible t 6) actual
  let good := atMost demand visibleForm
  let notarized := demand == 2
  let issue := if notarized then 2 else if before visibleForm terms then 3 else 4
  let result := if good then 1 else if visible t 7 then issue else 4
  openCase (rule [mark demand,mark visibleForm,mark result,due (result != 4) (3+put good 3)]) q
def axesP184 : List Row := [[1],[5],[0],[5,6,8],[0],[0],[1,2],[1,2],[0,1,2],[0,1,2]]
def askP184 : Ask := inspectOne 2
def judgeP184 (t : Time) : Row → Gate
  | [source,law,terms,actual] => factsP184 t source law terms actual askP184
  | _ => halt .shape
def P184 : Guard := profile axesP184 judgeP184

/-- P185. Публичная запись требует правильного реестра и времени. Преждевременная запись образует пробел. Для остальных случаев значимо знание. -/
def factsP185 (t : Time) (kind registry date bought knows : Nat) (q : Ask) : Gate :=
  let filed := on kind && registry == 8 && atMost date bought
  let gap := filed && before date 5
  let publicN := (filed && !gap) || (!filed && on knows)
  let result := if gap then 5 else if filed then 1 else 2 + knows
  openCase (rule [mark 6,mark result,holds publicN]) q
def axesP185 : List Row := [[1],[10],[0],[10],[0],[0],[1,2,3],[8,9],[4,8],[7,8],[0,1,2]]
def askP185 : Ask := restrict [(1,[4,5])] (inspectOne 2)
def judgeP185 (t : Time) : Row → Gate
  | [kind,registry,date,bought,knows] => factsP185 t kind registry date bought knows askP185
  | _ => halt .shape
def P185 : Guard := profile axesP185 judgeP185

/-- P186. На дату учитываются два платежа по нужной редакции. Переход связан с полной оплатой цены. -/
def factsP186 (t : Time) (second version : Nat) (q : Ask) : Gate :=
  let funds := put (live t 5) 3000 + put (live t 7 && on version) second
  openCase (rule [mark funds,balance 7000 0,pay 0 7000,tie 1 (fun x => .bound 10000 (put (off x) 10000)),balance 10000 3]) q
def axesP186 : List Row := [[1],[4,6,7],[0],[25],[0],[0],[3999,4000,4001],[1,2]]
def askP186 : Ask := inspectOne 1
def judgeP186 (t : Time) : Row → Gate
  | [second,version] => factsP186 t second version askP186
  | _ => halt .shape
def P186 : Guard := wider axesP186 6 (fun _ => true) judgeP186

/-- P187. Специальная дата имеет приоритет перед договорной в обе стороны. Цена учитывается независимо от перехода. -/
def factsP187 (t : Time) (start statute : Nat) (q : Ask) : Gate :=
  let day := if on statute then 9 else start
  openCase (rule [mark (1+statute),due (!live t day) 10000,balance 10000 1,due (!live t 7) 4000]) q
def axesP187 : List Row := [[1],[6,7,8,9],[0],[25],[0],[0],[6,7,12],[0,1]]
def askP187 : Ask := inspectOne 2
def judgeP187 (t : Time) : Row → Gate
  | [start,statute] => factsP187 t start statute askP187
  | _ => halt .shape
def P187 : Guard := profile axesP187 judgeP187

/-- P188. Оба конца интервала отражают два поступления. Отнесение к уступленной части предшествует вычету переданного в каждом из двух эпизодов. -/
def factsP188 (t : Time) (confirmed lot part : Nat) (q : Ask) : Gate :=
  let usable := visible t 12 && on lot
  let frac := part+1
  let floorN := 2000/frac - 800
  let unpaid := fun n => mark (floorN+(n/frac-1000))
  openCase (rule [unpaid (put usable confirmed),unpaid (if usable then confirmed else 1500),mark (800+1000),left 10000 (1000+1000+2000+1000),fun r => .state (r.get? 0 == r.get? 1)]) q
def axesP188 : List Row := [[1],[11],[0],[11,12],[0],[0],[0,1250,1500],[1,2],[0,1]]
def askP188 : Ask := inspectTwo 0 1
def judgeP188 (t : Time) : Row → Gate
  | [confirmed,lot,part] => factsP188 t confirmed lot part askP188
  | _ => halt .shape
def P188 : Guard := profile axesP188 judgeP188

/-- P189. Порок открывает возврат цены и отдельный вопрос об обеспечении. Только при отсутствии порока учитывается просроченный остаток с пределом поручительства. -/
def factsP189 (t : Time) (paid defect cap : Nat) (q : Ask) : Gate :=
  let dueSure := off defect && live t 21
  openCase (rule [holds (on defect),triggered 0 7000,zero,holds (on defect && cap > 0),least cap (put dueSure (10000-paid))]) q
def axesP189 : List Row := [[1],[20,21],[0],[25],[0],[0],[1000,8000,10000],[0,1],[0,4500,11000]]
def askP189 : Ask := inspectOne 1
def judgeP189 (t : Time) : Row → Gate
  | [paid,defect,cap] => factsP189 t paid defect cap askP189
  | _ => halt .shape
def P189 : Guard := profile axesP189 judgeP189

/-- P190. Объём берётся на момент перехода. Недостаток при существующем праве отличен от полного отсутствия. -/
def factsP190 (t : Time) (present volume : Nat) (q : Ask) : Gate :=
  let test := live t 7
  let available := put (on present) 9000
  let doc := rule [holds test,holds (test && off present),holds (test && on present && before available volume),over (put test volume) available]
  openCase doc (if test then q else fun _ => .inapplicable)
def axesP190 : List Row := [[1],[6,7,20],[0],[25],[0],[0],[0,1],[9000,9001,10000]]
def askP190 : Ask := restrict [(0,[0])] (inspectOne 3)
def judgeP190 (t : Time) : Row → Gate
  | [present,volume] => factsP190 t present volume askP190
  | _ => halt .shape
def P190 : Guard := profile axesP190 judgeP190

end Ledger
