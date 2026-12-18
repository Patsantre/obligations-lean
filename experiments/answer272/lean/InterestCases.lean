import Conditions

/-! Условия отдельных дел. Буква t обозначает время и трактовку.
Столбцы задаются уравнениями. Принимается полный набор связанных строк. -/
namespace Ledger
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-- P217. Для каждого дня платёж уменьшает базу с последующего дня. Новый эпизод требует перерыва до второго срока. -/
def factsP217 (t : Time) (paid day : Nat) (q : Ask) : Gate :=
  let base := fun d => put (live t d) ((if before d 5 then 5000 else 10000) - put (before day d) paid)
  let early := base 3 != 0
  let later := base 5 != 0 && base 4 == 0
  let start := if early then 3 else put later 5
  openCase (rule [mark (bit early + bit later),mark start,due (early && later) 5,share (base 3 + base 4 + base 5 + base 6) 100]) q
def axesP217 : List Row := [[1],[4,5,6],[0],[10],[0],[0],[4900,5000,10000],[2,3,4]]
def askP217 : Ask := inspectOne 3
def judgeP217 (t : Time) : Row → Gate
  | [paid,day] => factsP217 t paid day askP217
  | _ => halt .shape
def P217 : Guard := profile axesP217 judgeP217

/-- P218. Начислены 150 процентов, 40 штрафа и 60 дополнительных убытков. Излишки платежей погашают непокрытые убытки до дальнейшего уменьшения штрафа. -/
def factsP218 (t : Time) (interest fine damages : Nat) (q : Ask) : Gate :=
  let excessFunds := (interest-150)+(fine-40)+(damages-60)
  let penalty := 40-fine
  let loss := 60-damages
  openCase (rule [left (150-interest) (excessFunds-(loss+penalty)),left penalty (excessFunds-loss),left loss excessFunds,fun r => .recorded (r.foldl Nat.add 0)]) q
def axesP218 : List Row := [[1],[4],[0],[4],[0],[0],[0,150,200,210,211],[0,30,50],[0,10,120]]
def askP218 : Ask := inspectOne 3
def judgeP218 (t : Time) : Row → Gate
  | [interest,fine,damages] => factsP218 t interest fine damages askP218
  | _ => halt .shape
def P218 : Guard := profile axesP218 judgeP218

/-- P219. Условие и статус относятся к обеим сторонам. При неизвестности оцениваются обе версии, подлежит проверке и точность непогашенной доли. -/
def factsP219 (t : Time) (applies biz day paid : Nat) (q : Ask) : Gate :=
  let can := on applies && before day 4
  let unresolved := biz != 0 && can && (100-paid)%100 != 0
  let leaf := fun business => rule [due (on applies) biz,share (20000 + put (can && business) (100-paid)) 100,pay 1 paid]
  if !between 3 day 4 then halt .unsupported else if before 100 paid then halt .posting else if unresolved then halt .precision else openCase (refineFact biz leaf) q
def axesP219 : List Row := [[1],[4],[0],[4],[0],[0],[0,1],[0,1,2],[3,4],[0,100]]
def askP219 : Ask := inspectOne 2
def judgeP219 (t : Time) : Row → Gate
  | [applies,biz,day,paid] => factsP219 t applies biz day paid askP219
  | _ => halt .shape
def P219 : Guard := profile axesP219 judgeP219

/-- P220. Предложение об уменьшении проверяется по заявлению и границам на известных данных. До решения применяется начисленная сумма. -/
def factsP220 (t : Time) (proposal motion paid : Nat) (q : Ask) : Gate :=
  let low := (20000-paid)/100
  let high := 2*low
  let request := visible t 5 && proposal != high
  let impossible := request && (off motion || before high proposal)
  let below := request && !impossible && before proposal low
  let statusN := 1 + put impossible 2 + bit below
  openCase (rule [share (20000-paid) 100,tie 0 (fun x => .recorded (x+x)),mark statusN,due (on statusN) (if request then proposal else high)]) q
def axesP220 : List Row := [[1],[4],[0],[4,5],[0],[0],[199,200,201,400],[0,1],[0,5000]]
def askP220 : Ask := restrict [(2,[2,3])] (inspectOne 3)
def judgeP220 (t : Time) : Row → Gate
  | [proposal,motion,paid] => factsP220 t proposal motion paid askP220
  | _ => halt .shape
def P220 : Guard := profile axesP220 judgeP220

/-- P221. Ненадлежащее исполнение по умолчанию не прекращает передачу даже при полной компенсации. Применима оговорка о той же обязанности. -/
def factsP221 (t : Time) (defect clause paid : Nat) (q : Ask) : Gate :=
  let closed := atMost 400 paid && (off defect || on clause)
  openCase (rule [zero,left 400 paid,holds (!closed),balance 1 2]) q
def axesP221 : List Row := [[1],[20],[0],[30],[0],[0],[0,1],[0,1],[0,399,400]]
def askP221 : Ask := inspectOne 2
def judgeP221 (t : Time) : Row → Gate
  | [defect,clause,paid] => factsP221 t defect clause paid askP221
  | _ => halt .shape
def P221 : Guard := profile axesP221 judgeP221

/-- P222. Сначала проверяется сумма двух погашений с учётом переплат. При достаточном платеже требуется ещё полнота покрытия. -/
def factsP222 (t : Time) (fine damages coverage : Nat) (q : Ask) : Gate :=
  let credited := put (live t 18) damages
  let closed := put (atMost 500 (fine+credited)) coverage
  openCase (rule [left 100 (fine+(credited-400)),left 400 (credited+(fine-100)),holds (off closed),mark closed]) q
def axesP222 : List Row := [[1],[17,18],[0],[30],[0],[0],[99,100,101],[399,400,401],[0,1,2]]
def askP222 : Ask := restrict [(3,[2])] (inspectOne 2)
def judgeP222 (t : Time) : Row → Gate
  | [fine,damages,coverage] => factsP222 t fine damages coverage askP222
  | _ => halt .shape
def P222 : Guard := profile axesP222 judgeP222

/-- P223. Отказ по утрате интереса применяется только к неисполненной обязанности. Отсутствие иска при исполнении имеет отдельное основание. -/
def factsP223 (t : Time) (own lost already : Nat) (q : Ask) : Gate :=
  let release := live t 17 && on own && on lost && off already
  openCase (rule [holds (!release),balance 1 0,holds (!release && off already)]) q
def axesP223 : List Row := [[1],[16,17,20],[0],[30],[0],[0],[0,1],[0,1],[0,1]]
def askP223 : Ask := inspectOne 2
def judgeP223 (t : Time) : Row → Gate
  | [own,lost,already] => factsP223 t own lost already askP223
  | _ => halt .shape
def P223 : Guard := profile axesP223 judgeP223

/-- P224. Для непредписанного порядка нужны оба способа учёта возврата. Парный вопрос об остатках сохраняет обе графы даже при разном взыскании. -/
def factsP224 (t : Time) (later refund route : Nat) (q : Ask) : Gate :=
  let leaf := fun idx => rule [left (80+later) refund,mark ((80-refund)+later),diff 1 0,tie idx Term.recorded]
  openCase (if off route then join (leaf 0) (leaf 1) else leaf (route-1)) q
def axesP224 : List Row := [[1],[25],[0],[25],[0],[0],[0,10,50],[70,80,81,100,101,130,150,151],[0,1,2]]
def askP224 : Ask := inspectTwo 0 1
def judgeP224 (t : Time) : Row → Gate
  | [later,refund,route] => factsP224 t later refund route askP224
  | _ => halt .shape
def P224 : Guard := profile axesP224 judgeP224

/-- P225. Обратный интервал невозможен. Приоритет по той же вещи однозначен лишь при строгом разделении интервалов. -/
def factsP225 (t : Time) (lo hi item : Nat) (q : Ask) : Gate :=
  let same := item == 81
  let a := !same || atMost 4 hi
  let b := same && atMost lo 6
  let holder := put (!b) 6 + put (!a) 7
  let doc := rule [holds a,holds b,mark holder,holds (a && b)]
  if before hi lo then halt .impossible else openCase doc q
def axesP225 : List Row := [[1],[10],[0],[10],[0],[0],[3,4,6,7],[3,4,8],[81,82]]
def askP225 : Ask := restrict [(3,[1])] (inspectOne 2)
def judgeP225 (t : Time) : Row → Gate
  | [lo,hi,item] => factsP225 t lo hi item askP225
  | _ => halt .shape
def P225 : Guard := profile axesP225 judgeP225

/-- P226. Размер дополнительной ответственности ограничен отказом за вычетом доступного удовлетворения и специальной границей. -/
def factsP226 (t : Time) (refused direct special : Nat) (q : Ask) : Gate :=
  let limit := if on special then 25 else 100
  openCase (rule [mark 100,due (live t 12) refused,usedUp 1 direct,fun r => .bound limit (r.getD 1 0 - r.getD 2 0),positive 3]) q
def axesP226 : List Row := [[1],[11,12],[0],[31],[0],[0],[80,100],[0,30,80,90],[0,1]]
def askP226 : Ask := inspectOne 3
def judgeP226 (t : Time) : Row → Gate
  | [refused,direct,special] => factsP226 t refused direct special askP226
  | _ => halt .shape
def P226 : Guard := profile axesP226 judgeP226

/-- P227. Источники либо независимы, либо вложены. Верхняя и нижняя границы остатка и выбранная из них согласуются с доступной суммой. -/
def factsP227 (t : Time) (a b shared : Nat) (q : Ask) : Gate :=
  openCase (rule [left 300000 (a+b),left 300000 (max a b),tie shared Term.recorded,balance 300000 2]) q
def axesP227 : List Row := [[1],[12],[0],[31],[0],[0],[0,30000,50000],[50000,280000,300000],[0,1]]
def askP227 : Ask := inspectOne 2
def judgeP227 (t : Time) : Row → Gate
  | [a,b,shared] => factsP227 t a b shared askP227
  | _ => halt .shape
def P227 : Guard := profile axesP227 judgeP227

/-- P228. Оповещение требует правильного адресата после вызова и до уплаты. Предел возражения определяется по оспоренной части. -/
def factsP228 (t : Time) (notice recipient beginN : Nat) (q : Ask) : Gate :=
  let protectedN := recipient == 2 && between 14 notice 17
  openCase (rule [mark 100,due (!protectedN) 100,pay 1 beginN,diff 0 2]) q
def axesP228 : List Row := [[1],[22],[0],[30],[0],[0],[0,12,14,17,18],[2,9],[50,70]]
def askP228 : Ask := inspectOne 3
def judgeP228 (t : Time) : Row → Gate
  | [notice,recipient,beginN] => factsP228 t notice recipient beginN askP228
  | _ => halt .shape
def P228 : Guard := profile axesP228 judgeP228

end Ledger
