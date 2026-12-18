import Conditions

/-! Условия отдельных дел. Буква t обозначает время и трактовку.
Столбцы задаются уравнениями. Принимается полный набор связанных строк. -/
namespace Ledger
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-- P241. Надлежащий отказ может прекратить последнюю единицу при доказанной просрочке уже с совпадающего момента, в пределах среза. -/
def factsP241 (t : Time) (served sender delay : Nat) (q : Ask) : Gate :=
  let effective := sender == 4 && atMost 3 delay && between delay served 8
  openCase (rule [holds effective,balance 2 0,tie 0 Term.recorded]) q
def axesP241 : List Row := [[1],[8],[0],[10],[0],[0],[2,3,4,9],[4,9],[2,3,4]]
def askP241 : Ask := inspectOne 0
def judgeP241 (t : Time) : Row → Gate
  | [served,sender,delay] => factsP241 t served sender delay askP241
  | _ => halt .shape
def P241 : Guard := profile axesP241 judgeP241

/-- P242. Выбранный отрезок должен быть свободен от препятствия целиком. Один отказ по двум единицам составляет одну запись. -/
def factsP242 (t : Time) (blocked part day : Nat) (q : Ask) : Gate :=
  let lo := bit (on part)
  let amount := 1+bit (part == 2)
  let valid := atMost 3 day || atMost blocked lo
  openCase (rule [holds valid,left 2 (put valid amount),tie 0 Term.recorded]) q
def axesP242 : List Row := [[1],[8],[0],[10],[0],[0],[1,2],[0,1,2],[2,3]]
def askP242 : Ask := inspectOne 1
def judgeP242 (t : Time) : Row → Gate
  | [blocked,part,day] => factsP242 t blocked part day askP242
  | _ => halt .shape
def P242 : Guard := profile axesP242 judgeP242

/-- P243. Интервалы полуоткрытые. Пересечение с периодом до утраты отличается от активности в самой точке утраты. -/
def factsP243 (t : Time) (start finish probe : Nat) (q : Ask) : Gate :=
  let active := atMost start probe && before probe finish
  let overlap := before (max 7 start) (min 12 finish)
  let doc := rule [holds active,holds (!overlap),balance 1 0]
  if before finish start then halt .impossible else openCase doc q
def axesP243 : List Row := [[1],[12],[0],[20],[0],[0],[6,8,12],[7,10,13],[7,8,9,10,12]]
def askP243 : Ask := inspectOne 2
def judgeP243 (t : Time) : Row → Gate
  | [start,finish,probe] => factsP243 t start finish probe askP243
  | _ => halt .shape
def P243 : Guard := profile axesP243 judgeP243

/-- P244. Проверяются ответчик, время и освобождение. Обратное требование не уменьшает основной долг. -/
def factsP244 (t : Time) (who defence day : Nat) (q : Ask) : Gate :=
  let proper := who == 4
  let owed := proper && off defence && between 2 day 3
  let doc := rule [holds (!proper),due owed 40,due owed 3,mark 2]
  openCase doc (if proper then q else fun _ => .inapplicable)
def axesP244 : List Row := [[1],[8],[0],[10],[0],[0],[3,4,7],[0,1],[2,3,4]]
def askP244 : Ask := restrict [(0,[1])] (inspectOne 1)
def judgeP244 (t : Time) : Row → Gate
  | [who,defence,day] => factsP244 t who defence day askP244
  | _ => halt .shape
def P244 : Guard := profile axesP244 judgeP244

/-- P245. По каждой единице за каждый день проверяется наличие хотя бы одного препятствия. Совпавший день одной единицы учитывается однократно. -/
def factsP245 (t : Time) (size finish extra : Nat) (q : Ask) : Gate :=
  let cover := fun d => bit (before d finish || (on extra && atMost 2 d)) + bit (size == 2 && before d finish)
  let excluded := cover 1 + cover 2 + cover 3
  openCase (rule [left 6 excluded,balance 6 0,mark (cover 2)]) q
def axesP245 : List Row := [[1],[3],[0],[10],[0],[0],[1,2],[2,3,4],[0,1]]
def askP245 : Ask := inspectOne 0
def judgeP245 (t : Time) : Row → Gate
  | [size,finish,extra] => factsP245 t size finish extra askP245
  | _ => halt .shape
def P245 : Guard := profile axesP245 judgeP245

/-- P246. Независимые статьи имеют одинаковый размер. Неизвестное наличие второй существенно только при изменении суммы в пределах ограничения. -/
def factsP246 (t : Time) (fixed n cap extra : Nat) (q : Ask) : Gate :=
  let varies := off fixed && extra == 2 && before (min n cap) (min (n+n) cap)
  let leaf := fun second => rule [mark (1+bit varies),least cap (if on fixed then cap else n+put second n)]
  openCase (refineFact extra leaf) q
def axesP246 : List Row := [[1],[15],[0],[20],[0],[0],[0,1],[40,79,80],[40,80],[0,1,2]]
def askP246 : Ask := inspectOne 1
def judgeP246 (t : Time) : Row → Gate
  | [fixed,n,cap,extra] => factsP246 t fixed n cap extra askP246
  | _ => halt .shape
def P246 : Guard := wider axesP246 7 (atMost 1) judgeP246

/-- P247. База договорного возмещения вычисляется до оценки акта. При несовместимом акте сохраняется только установленная база. -/
def factsP247 (t : Time) (issue intent ruling : Nat) (q : Ask) : Gate :=
  let gross := min 80000 (((90000+30000-10000)*8)/10)
  let heard := ruling != 0 && visible t 20
  let clash := heard && (off issue || (off intent && before ruling gross))
  let pending := on issue && on intent && !heard
  let award := if heard then ruling else gross
  let doc := rule [least 80000 (((90000+30000-10000)*8)/10),due (!pending) award,pay 1 25000,holds pending]
  if clash then .stop .evidence (readOne gross) else openCase doc q
def axesP247 : List Row := [[1],[16],[0],[19,20,30],[0],[0],[0,1],[0,1],[0,65000,80000]]
def askP247 : Ask := inspectOne 0
def judgeP247 (t : Time) : Row → Gate
  | [issue,intent,ruling] => factsP247 t issue intent ruling askP247
  | _ => halt .shape
def P247 : Guard := profile axesP247 judgeP247

/-- P248. Собственная действительность оговорки необходима. В автономной ветви неустановленное состояние основного договора не определяет исход. -/
def factsP248 (t : Time) (autonomy defect own : Nat) (q : Ask) : Gate :=
  let applies := on own && (on autonomy || off defect)
  let unknown := on own && off autonomy && defect == 3
  openCase (rule [mark (bit applies + put unknown 2),due applies 80000,pay 1 25000]) q
def axesP248 : List Row := [[1],[16],[0],[30],[0],[0],[0,1],[0,1,2,3],[0,1]]
def askP248 : Ask := restrict [(0,[2])] (inspectOne 2)
def judgeP248 (t : Time) : Row → Gate
  | [autonomy,defect,own] => factsP248 t autonomy defect own askP248
  | _ => halt .shape
def P248 : Guard := profile axesP248 judgeP248

/-- P249. Идентичность причинителя проверяется отдельно от сторон соглашения. Остаток деликтного требования ограничивает переход после обеих выплат. -/
def factsP249 (t : Time) (actor wrong : Nat) (q : Ask) : Gate :=
  let proper := off actor
  let paid := put proper (put (live t 9) 10000 + put (live t 14) 5000)
  let available := put proper 70000 - paid
  let cover := put (on wrong) (put (live t 12) 35000 + put (live t 16) 40000)
  let doc := rule [holds (!proper),left available cover,balance available 1,mark paid]
  openCase doc (if proper then q else fun _ => .inapplicable)
def axesP249 : List Row := [[1],[11,12,16],[0],[30],[0],[0],[0,1,2],[0,1]]
def askP249 : Ask := restrict [(0,[1])] (inspectOne 2)
def judgeP249 (t : Time) : Row → Gate
  | [actor,wrong] => factsP249 t actor wrong askP249
  | _ => halt .shape
def P249 : Guard := profile axesP249 judgeP249

/-- P250. Три специально названных вида соглашений дополняют общую область. Удержание 25000 учитывается один раз. -/
def factsP250 (t : Time) (kind person business : Nat) (q : Ask) : Gate :=
  let active := on business || (on person && between 1 kind 3)
  openCase (rule [holds active,triggered 0 80000,pay 1 25000]) q
def axesP250 : List Row := [[1],[16],[0],[30],[0],[0],[0,1,2,3],[0,1],[0,1]]
def askP250 : Ask := inspectOne 2
def judgeP250 (t : Time) : Row → Gate
  | [kind,person,business] => factsP250 t kind person business askP250
  | _ => halt .shape
def P250 : Guard := profile axesP250 judgeP250

end Ledger
