import Conditions

/-! Условия отдельных дел. Буква t обозначает время и трактовку.
Столбцы задаются уравнениями. Принимается полный набор связанных строк. -/
namespace Ledger
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-- P191. Часть убытка, уже включённая в возврат, не может превышать доказанное превышение обычной затраты. -/
def factsP191 (t : Time) (cost usual included own : Nat) (q : Ask) : Gate :=
  let charged := visible t 23 && on own
  let excess := cost-usual
  if charged && before excess included then halt .posting else openCase (rule [mark 7000,left (put charged excess) included,total 0 1]) q
def axesP191 : List Row := [[1],[21],[0],[22,23,25],[0],[0],[40,120,121],[50,100],[0,20],[0,1]]
def askP191 : Ask := inspectOne 2
def judgeP191 (t : Time) : Row → Gate
  | [cost,usual,included,own] => factsP191 t cost usual included own askP191
  | _ => halt .shape
def P191 : Guard := profile axesP191 judgeP191

/-- P192. Сумма спорного платежа сама не устанавливает размер убытков. Риск второго приобретателя требует относимого знания к платежу и доступности подтверждения. -/
def factsP192 (t : Time) (bank aware own cash : Nat) (q : Ask) : Gate :=
  let paid := on bank
  openCase (rule [due paid cash,holds (paid && visible t 13),holds (paid && on own && atMost aware 12 && visible t 15),holds (before 7 8)]) q
def axesP192 : List Row := [[1],[12],[0],[12,14,15],[0],[0],[0,1],[11,12,13],[0,1],[200,300]]
def askP192 : Ask := inspectOne 2
def judgeP192 (t : Time) : Row → Gate
  | [bank,aware,own,cash] => factsP192 t bank aware own cash askP192
  | _ => halt .shape
def P192 : Guard := profile axesP192 judgeP192

/-- P193. Два порядка согласия различимы до доставки после договора. Наступление обеих границ приводит к общей дате. -/
def factsP193 (t : Time) (delivery delay : Nat) (q : Ask) : Gate :=
  let made := live t 2
  let waiting := made && !live t delivery
  let day := max delivery delay
  let moved := live t day
  let phase := fun kind => if waiting then kind else if !made then 5 else 3+bit moved
  openCase (rule [mark (phase 1),mark (phase 2),holds (!moved),balance 1 2,due moved day]) q
def axesP193 : List Row := [[1],[1,3,4,6,7],[0],[10],[0],[0],[4,7],[3,6]]
def askP193 : Ask := restrict [(4,[0])] (inspectOne 4)
def judgeP193 (t : Time) : Row → Gate
  | [delivery,delay] => factsP193 t delivery delay askP193
  | _ => halt .shape
def P193 : Guard := profile axesP193 judgeP193

/-- P194. Отсрочка и доставка именно названной редакции нужны вместе. Сохраняется прежний должник до более поздней границы. -/
def factsP194 (t : Time) (day version : Nat) (q : Ask) : Gate :=
  let proper := version == 4 && live t day
  let started := proper && live t 6
  openCase (rule [mark (2+bit proper+bit started),mark (6+bit started),due started (max 6 day)]) q
def axesP194 : List Row := [[1],[3,4,5,6,7],[0],[10],[0],[0],[4,7],[4,9]]
def askP194 : Ask := inspectOne 1
def judgeP194 (t : Time) : Row → Gate
  | [day,version] => factsP194 t day version askP194
  | _ => halt .shape
def P194 : Guard := profile axesP194 judgeP194

/-- P195. Предпринимательский режим требует состава лиц. Освобождение снимает прежнего должника, субсидиарность меняет вид ответственности. -/
def factsP195 (t : Time) (term business : Nat) (q : Ask) : Gate :=
  let blocked := live t 2 && off business
  let enters := on business && live t 2
  let doc := rule [holds (!(enters && on term)),holds enters,due enters (term+1),holds blocked]
  openCase doc q blocked
def axesP195 : List Row := [[1],[1,2,9],[0],[10],[0],[0],[0,1,2],[0,1]]
def askP195 : Ask := inspectOne 2
def judgeP195 (t : Time) : Row → Gate
  | [term,business] => factsP195 t term business askP195
  | _ => halt .shape
def P195 : Guard := profile axesP195 judgeP195

/-- P196. Оформление того же долга и другие доказательства оцениваются отдельно. Специальная недействительность не восполняется доказательствами. -/
def factsP196 (t : Time) (paper own other invalid registry : Nat) (q : Ask) : Gate :=
  let missing := !(on paper && on own)
  let voided := missing && on invalid
  let gap := missing && off invalid && off other
  openCase (rule [mark (bit voided + put gap 3),mark (put voided 4 + put gap 5 + bit (!gap && !voided && off registry))]) q
def axesP196 : List Row := [[1],[9],[0],[9],[0],[0],[0,1],[0,1],[0,1],[0,1],[0,1]]
def askP196 : Ask := restrict [(1,[5])] (inspectOne 1)
def judgeP196 (t : Time) : Row → Gate
  | [paper,own,other,invalid,registry] => factsP196 t paper own other invalid registry askP196
  | _ => halt .shape
def P196 : Guard := profile axesP196 judgeP196

/-- P197. Для личного возражения значима дата до перевода. В самостоятельном расчёте чужим встречным требованием распорядиться нельзя. -/
def factsP197 (t : Time) (basis day owner : Nat) (q : Ask) : Gate :=
  let personal := off basis && before day 2
  let used := put (owner == 7) 70
  openCase (rule [holds (atMost day 4 && (personal || basis == 2)),left 100 used,left 80 used]) q
def axesP197 : List Row := [[1],[4],[0],[4],[0],[0],[0,1,2],[1,2,5],[6,7]]
def askP197 : Ask := inspectOne 1
def judgeP197 (t : Time) : Row → Gate
  | [basis,day,owner] => factsP197 t basis day owner askP197
  | _ => halt .shape
def P197 : Guard := profile axesP197 judgeP197

/-- P198. Срок и исполнение проверяются до вопроса об исключении. Чужой акт 82 предполагается различимым независимо от дня 6. Отсутствие требования сохраняется отдельным нулём. -/
def factsP198 (t : Time) (act done : Nat) (q : Ask) : Gate :=
  let pending := live t 3 && !between 1 done t.cut
  let known := visible t 6 || act != 81
  let claim := pending && known && act != 81
  openCase (rule [mark (bit claim + put (pending && !known) 2),due claim 7,due claim 5,due claim 81]) q
def axesP198 : List Row := [[1],[2,3,4],[0],[5,6],[0],[0],[81,82],[0,3,4,5]]
def askP198 : Ask := restrict [(0,[2])] (inspectOne 1)
def judgeP198 (t : Time) : Row → Gate
  | [act,done] => factsP198 t act done askP198
  | _ => halt .shape
def P198 : Guard := profile axesP198 judgeP198

/-- P199. Обязательство залогодателя связано с сохранённым должником или прямым согласием. Предел един независимо от числа лиц. -/
def factsP199 (t : Time) (released assent value senior : Nat) (q : Ask) : Gate :=
  let stands := off released || on assent
  openCase (rule [holds (off released),holds (on assent),due stands 70,usedUp 2 (value-senior)]) q
def axesP199 : List Row := [[1],[4],[0],[4],[0],[0],[0,1],[0,1],[90,100,150],[30,90]]
def askP199 : Ask := inspectOne 3
def judgeP199 (t : Time) : Row → Gate
  | [released,assent,value,senior] => factsP199 t released assent value senior askP199
  | _ => halt .shape
def P199 : Guard := profile axesP199 judgeP199

/-- P200. Сохранение обеспечения зависит от тождества актива и приобретения не позже перевода. Отрицательные факты предполагаются известными до поступления положительного подтверждения. -/
def factsP200 (t : Time) (asset day : Nat) (q : Ask) : Gate :=
  let same := asset == 11 && atMost day 2
  let known := visible t 5 || !same
  openCase (rule [mark (if known then 2-bit same else 3),due known (6+bit same),due (known && same) 70]) q
def axesP200 : List Row := [[1],[4],[0],[4,5],[0],[0],[11,12],[1,2,3]]
def askP200 : Ask := restrict [(0,[3])] (inspectOne 2)
def judgeP200 (t : Time) : Row → Gate
  | [asset,day] => factsP200 t asset day askP200
  | _ => halt .shape
def P200 : Guard := profile axesP200 judgeP200

/-- P201. Из стоимости вычитаются оба платежа, из долга только его погашение. Недостаток имущества не разрешает несовместимую проводку. -/
def factsP201 (t : Time) (cap other paid : Nat) (q : Ask) : Gate :=
  let earlier := put (live t 4) other
  let here := put (live t 6) paid
  let doc := rule [left 100 here,least 100 (cap-earlier),pay 1 here,holds (atMost (earlier+here) cap)]
  if before cap (earlier+here) then halt .posting else openCase doc q
def axesP201 : List Row := [[1],[5,6],[0],[10],[0],[0],[70,130],[10,20,60],[10,11,50]]
def askP201 : Ask := inspectOne 2
def judgeP201 (t : Time) : Row → Gate
  | [cap,other,paid] => factsP201 t cap other paid askP201
  | _ => halt .shape
def P201 : Guard := wider axesP201 6 (fun _ => true) judgeP201

/-- P202. Законный переход отнесён к событию. При особой норме его дополняет одобрение дня 4. -/
def factsP202 (t : Time) (special vote : Nat) (q : Ask) : Gate :=
  let ready := live t 2
  let approved := off special || (live t 4 && vote == 2)
  let change := ready && approved
  openCase (rule [mark (6+bit change),due change (2+2*special),holds (ready && !approved),mark 100]) q
def axesP202 : List Row := [[1],[1,2,3,5],[0],[10],[0],[0],[0,1],[0,1,2]]
def askP202 : Ask := inspectOne 0
def judgeP202 (t : Time) : Row → Gate
  | [special,vote] => factsP202 t special vote askP202
  | _ => halt .shape
def P202 : Guard := profile axesP202 judgeP202

/-- P203. Права и обязанности передаются совместно с учётом порока частей и заключения. При пробеле проверяются отсутствие заключения и обе оценки делимости. -/
def factsP203 (t : Time) (bad separable : Nat) (q : Ask) : Gate :=
  let effective := live t 10
  let missing := effective && on separable && bad != 0 && !visible t 22
  let resolved := effective && !missing
  let price := fun split => off bad || (on bad && split)
  let cash := resolved && price (on separable)
  let task := resolved && (off bad || (bad == 2 && on separable))
  let read := if price false == price true then readOne (bit (price true)) else View.unknown
  let doc := rule [holds cash,holds task,holds (resolved && !cash),holds (resolved && !task),holds missing,triggered 0 (10000-3000),triggered 1 (10-4)]
  openCase doc (if missing then fun _ => read else q)
def axesP203 : List Row := [[1],[8,10,20],[0],[20,24],[0],[0],[0,1,2,3],[0,1]]
def askP203 : Ask := inspectOne 0
def judgeP203 (t : Time) : Row → Gate
  | [bad,separable] => factsP203 t bad separable askP203
  | _ => halt .shape
def P203 : Guard := profile axesP203 judgeP203

end Ledger
