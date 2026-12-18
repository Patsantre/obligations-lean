import Conditions

/-! Условия отдельных дел. Буква t обозначает время и трактовку.
Столбцы задаются уравнениями. Принимается полный набор связанных строк. -/
namespace Ledger
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-- P204. Просрочка сохраняется в истории даже после полного выполнения. Обязанность по убыткам уже могла возникнуть. -/
def factsP204 (t : Time) (finish : Nat) (q : Ask) : Gate :=
  let violation := live t 21 && before 20 finish
  openCase (rule [due (!live t finish) (10-4-2),due violation 40,positive 1,holds violation]) q
def axesP204 : List Row := [[1],[20,21,22],[0],[30],[0],[0],[19,20,21,22]]
def askP204 : Ask := inspectOne 2
def judgeP204 (t : Time) : Row → Gate
  | [finish] => factsP204 t finish askP204
  | _ => halt .shape
def P204 : Guard := profile axesP204 judgeP204

/-- P205. Доход относится к тому же интересу, восстановление к конкретному ущербу. Чужая статья оставляет связь открытой. -/
def factsP205 (t : Time) (gain repaired paid head : Nat) (q : Ask) : Gate :=
  let linked := head == 7
  let dueN : Field := fun r => .rest (r.getD 0 0 + r.getD 1 0) (r.getD 2 0 + paid)
  openCase (rule [due linked 60,due linked (max gain (100-70)),usedUp 0 repaired,dueN,tie 3 (fun x => .recorded (bit (x>0) + put (!linked) 2))]) q
def axesP205 : List Row := [[1],[6],[0],[6],[0],[0],[20,30,40],[20,70],[15,16,80],[7,8]]
def askP205 : Ask := restrict [(4,[2])] (inspectOne 3)
def judgeP205 (t : Time) : Row → Gate
  | [gain,repaired,paid,head] => factsP205 t gain repaired paid head askP205
  | _ => halt .shape
def P205 : Guard := profile axesP205 judgeP205

/-- P206. Условие о месте и дне имеет приоритет. Нельзя заменять отсутствующую сопоставимую котировку другой датой. -/
def factsP206 (t : Time) (special town : Nat) (q : Ask) : Gate :=
  let date := if on special then 8 else 6
  let place := if on special then town else 1
  let known := visible t date
  let comparable := place != 3
  let price := if date == 6 then 10 else if on place then 12 else 15
  openCase (rule [mark (if known then 1+put (!comparable) 2 else 2),due known place,due known date,due (known && comparable) (2*price)]) q
def axesP206 : List Row := [[1],[6],[0],[7,8,9],[0],[0],[0,1],[1,2,3]]
def askP206 : Ask := restrict [(0,[2]),(0,[3])] (inspectOne 3)
def judgeP206 (t : Time) : Row → Gate
  | [special,town] => factsP206 t special town askP206
  | _ => halt .shape
def P206 : Guard := profile axesP206 judgeP206

/-- P207. При доказанной возможности определяется разность чистых результатов, затраты в фактическом сценарии могут превысить выручку. -/
def factsP207 (t : Time) (saved revenue cost chance : Nat) (q : Ask) : Gate :=
  openCase (rule [over (put (on chance) (100+cost)) (saved+revenue),tie 0 Term.recorded,positive 1]) q
def axesP207 : List Row := [[1],[6],[0],[6],[0],[0],[30,100],[0,50,80],[0,10],[0,1]]
def askP207 : Ask := inspectOne 1
def judgeP207 (t : Time) : Row → Gate
  | [saved,revenue,cost,chance] => factsP207 t saved revenue cost chance askP207
  | _ => halt .shape
def P207 : Guard := profile axesP207 judgeP207

/-- P208. При отсутствии причинности установлен отказ. Без видимой положительной оценки доказанная потеря не даёт определённой суммы. -/
def factsP208 (t : Time) (cause order valuation : Nat) (q : Ask) : Gate :=
  let assessed := on order && visible t 9
  let award := on cause && assessed && valuation != 0
  let statusN := if off cause then 4 else if !assessed then 2 else if award then 1 else 3
  openCase (rule [mark statusN,due award valuation,positive 1]) q
def axesP208 : List Row := [[1],[6],[0],[8,9],[0],[0],[0,1],[0,1],[0,40,41]]
def askP208 : Ask := restrict [(0,[2,3])] (inspectOne 1)
def judgeP208 (t : Time) : Row → Gate
  | [cause,order,valuation] => factsP208 t cause order valuation askP208
  | _ => halt .shape
def P208 : Guard := profile axesP208 judgeP208

/-- P209. Доступность сведений проверяется отдельно от периода угрозы. Состоявшееся нарушение отличается от основания пресечения. -/
def factsP209 (t : Time) (who committed known : Nat) (q : Ask) : Gate :=
  let event := who == 3 && live t 3
  let finding := put event (1+bit (!visible t known))
  let injunction := put (!live t 6) finding
  let doc := rule [mark injunction,due (on committed) finding,due (on injunction) 3,due (on injunction) 4]
  if before t.seen t.cut then halt .time else openCase doc q
def axesP209 : List Row := [[1],[2,3,5,6],[0],[5,8],[0],[0],[3,8],[0,1],[3,5,6,7]]
def askP209 : Ask := inspectOne 0
def judgeP209 (t : Time) : Row → Gate
  | [who,committed,known] => factsP209 t who committed known askP209
  | _ => halt .shape
def P209 : Guard := profile axesP209 judgeP209

/-- P210. Замещённые секции исключаются из рыночной части. Учитывается чистая разница по всей покрытой группе. -/
def factsP210 (t : Time) (quantity cash spot fill : Nat) (q : Ask) : Gate :=
  let terminated := live t 24
  let purchased := put (live t 25) quantity
  let rest := put (terminated && on fill) (4-purchased)
  openCase (rule [due (!terminated) 4,over (cash*purchased+spot*rest) (1000*(purchased+rest)),positive 1]) q
def axesP210 : List Row := [[1],[23,24,26],[0],[30],[0],[0],[0,2,4],[600,1300],[1300,1400],[0,1]]
def askP210 : Ask := inspectOne 2
def judgeP210 (t : Time) : Row → Gate
  | [quantity,cash,spot,fill] => factsP210 t quantity cash spot fill askP210
  | _ => halt .shape
def P210 : Guard := profile axesP210 judgeP210

/-- P211. Единую цену проверяет пересечение двух интервалов. Положительная разница фиксирует границу, нулевая задаёт одностороннее ограничение. -/
def factsP211 (t : Time) (ask bid contract : Nat) (q : Ask) : Gate :=
  let loss1 := contract+ask-200
  let loss2 := 100-bid
  let floorN := max (put (loss1 != 0) ask) (100-loss2)
  let ceiling := min (200+loss1-contract) (if loss2 == 0 then 200 else bid)
  openCase (rule [over (contract+ask) 200,over 100 bid,holds (atMost floorN ceiling),triggered 2 floorN]) q
def axesP211 : List Row := [[1],[26],[0],[26],[0],[0],[89,90,91,100],[89,90,100,110],[110,130]]
def askP211 : Ask := restrict [(2,[0])] (inspectOne 3)
def judgeP211 (t : Time) : Row → Gate
  | [ask,bid,contract] => factsP211 t ask bid contract askP211
  | _ => halt .shape
def P211 : Guard := profile axesP211 judgeP211

/-- P212. В узком профиле номер 2 обозначает подтверждённую независимость, повтор 1 отклоняет статью. Одних номеров вне этого допущения недостаточно. -/
def factsP212 (t : Time) (kind unitCost existsLoss : Nat) (q : Ask) : Gate :=
  let collision := on existsLoss && on kind
  let difference := 2*(unitCost-1000)
  let doc := rule [holds collision,due (!collision) (put (on existsLoss) 600 + difference),positive 1]
  openCase doc q collision
def axesP212 : List Row := [[1],[26],[0],[30],[0],[0],[1,2],[1000,1300,1400],[0,1]]
def askP212 : Ask := restrict [(0,[1])] (inspectOne 1)
def judgeP212 (t : Time) : Row → Gate
  | [kind,unitCost,existsLoss] => factsP212 t kind unitCost existsLoss askP212
  | _ => halt .shape
def P212 : Guard := profile axesP212 judgeP212

/-- P213. В режиме зачётной неустойки платежи сперва уменьшают превышение убытков, затем санкцию. Равенство в одной точке отлично от совпадения режимов. -/
def factsP213 (t : Time) (expense paid option : Nat) (q : Ask) : Gate :=
  let outside := put (off option) (expense-50)
  let shift := put (off option) (paid-outside)
  openCase (rule [left 50 shift,left outside paid,mark 50,fun r => .state (r.getD 0 0 + r.getD 1 0 == r.getD 2 0),holds (on option)]) q
def axesP213 : List Row := [[1],[6],[0],[6],[0],[0],[40,60],[0,1,50],[0,1]]
def askP213 : Ask := inspectOne 3
def judgeP213 (t : Time) : Row → Gate
  | [expense,paid,option] => factsP213 t expense paid option askP213
  | _ => halt .shape
def P213 : Guard := profile axesP213 judgeP213

/-- P214. Превышение ограничено пределом на убытки. Переплата по одной статье уменьшает другую без двойного списания. -/
def factsP214 (t : Time) (cost fee cap payment damages : Nat) (q : Ask) : Gate :=
  let extra := min cap (cost-fee)
  openCase (rule [left fee (payment+(damages-extra)),left extra (damages+(payment-fee)),total 0 1]) q
def axesP214 : List Row := [[1],[6],[0],[6],[0],[0],[30,100],[10,40],[0,30,90],[0,50],[0,20,50]]
def askP214 : Ask := inspectOne 2
def judgeP214 (t : Time) : Row → Gate
  | [cost,fee,cap,payment,damages] => factsP214 t cost fee cap payment damages askP214
  | _ => halt .shape
def P214 : Guard := wider axesP214 8 (fun _ => true) judgeP214

/-- P215. Две дневные базы. Сверх процентов взыскивается только непокрытая часть ущерба. Переплаты по разным статьям перераспределяются. -/
def factsP215 (t : Time) (principal interest loss : Nat) (q : Ask) : Gate :=
  let charge := (10000 + (10000-principal))/100
  let extra := 220-charge
  openCase (rule [share (20000-principal) 100,left charge (interest+(loss-extra)),left extra (loss+(interest-charge)),left 10000 principal]) q
def axesP215 : List Row := [[1],[4],[0],[4],[0],[0],[0,5000,10000],[0,20,160],[10,80,200]]
def askP215 : Ask := inspectOne 1
def judgeP215 (t : Time) : Row → Gate
  | [principal,interest,loss] => factsP215 t principal interest loss askP215
  | _ => halt .shape
def P215 : Guard := profile axesP215 judgeP215

/-- P216. Дополнительные убытки равны превышению над суммой процентов по тому же эпизоду, включая точку равенства. -/
def factsP216 (t : Time) (cost principal : Nat) (q : Ask) : Gate :=
  openCase (rule [share (20000-principal) 100,balance cost 0,total 0 1]) q
def axesP216 : List Row := [[1],[4],[0],[4],[0],[0],[0,149,150,151],[0,5000,10000]]
def askP216 : Ask := inspectOne 1
def judgeP216 (t : Time) : Row → Gate
  | [cost,principal] => factsP216 t cost principal askP216
  | _ => halt .shape
def P216 : Guard := profile axesP216 judgeP216

end Ledger
