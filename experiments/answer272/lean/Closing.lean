import Conditions

/-! Условия отдельных дел. Буква t обозначает время и трактовку.
Столбцы задаются уравнениями. Принимается полный набор связанных строк. -/
namespace Ledger
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-- P251. Границы прекращаемой части лежат внутри номинала. При неделимости допустим только весь предмет. Платёж не списывается сверх остатка. -/
def factsP251 (t : Time) (lo hi divisible : Nat) (q : Ask) : Gate :=
  let validPart := atMost lo hi && atMost hi 120000 && (on divisible || (off lo && hi == 120000))
  let doc := rule [holds validPart,left (put validPart hi) lo,balance (put validPart 120000 - put (live t 15) 30000) 1]
  openCase doc (if validPart then q else fun _ => .inapplicable)
def axesP251 : List Row := [[1],[12,15],[0],[30],[0],[0],[0,20000,40000,40001],[40000,120000,120001],[0,1]]
def askP251 : Ask := restrict [(0,[0])] (inspectOne 2)
def judgeP251 (t : Time) : Row → Gate
  | [lo,hi,divisible] => factsP251 t lo hi divisible askP251
  | _ => halt .shape
def P251 : Guard := profile axesP251 judgeP251

/-- P252. Запись о выходе по своей сделке отделена от действия после двух дней предупреждения. Цену этот выход не меняет. -/
def factsP252 (t : Time) (own exitRight delivery day : Nat) (q : Ask) : Gate :=
  let served := on own && on exitRight && delivery != 0 && live t day
  openCase (rule [holds served,due served (day+2),holds (!(served && live t (day+2))),mark 120000]) q
def axesP252 : List Row := [[1],[12,13],[0],[30],[0],[0],[0,1],[0,1],[0,1,2],[11,12]]
def askP252 : Ask := inspectOne 3
def judgeP252 (t : Time) : Row → Gate
  | [own,exitRight,delivery,day] => factsP252 t own exitRight delivery day askP252
  | _ => halt .shape
def P252 : Guard := profile axesP252 judgeP252

/-- P253. Передача прекращается при соглашении. Последующая оплата относится к остатку цены. Чертежи возвращаются по собственному условию. -/
def factsP253 (t : Time) (agreed met : Nat) (q : Ask) : Gate :=
  let effect := on agreed && live t 12
  openCase (rule [holds (!effect),left 120000 (put effect 40000 + put (live t 15) 30000),holds (effect && on met && live t 18)]) q
def axesP253 : List Row := [[1],[11,12,17,18,19],[0],[30],[0],[0],[0,1],[0,1]]
def askP253 : Ask := inspectOne 2
def judgeP253 (t : Time) : Row → Gate
  | [agreed,met] => factsP253 t agreed met askP253
  | _ => halt .shape
def P253 : Guard := profile axesP253 judgeP253

/-- P254. Назначение на одну обязанность отличается от порядка зачёта по обеим. Неизрасходованная сумма не уменьшает иное требование без указания. -/
def factsP254 (t : Time) (cash method : Nat) (q : Ask) : Gate :=
  let a := if method == 2 then cash-25 else cash
  let b := if off method then 0 else if on method then cash-35 else cash
  openCase (rule [left 35 a,left 25 b,fun r => .rest cash ((35-r.getD 0 0)+(25-r.getD 1 0)),fun r => .recorded (bit (r.getD 0 0 != 0) + bit (r.getD 1 0 != 0))]) q
def axesP254 : List Row := [[1],[20],[0],[20],[0],[0],[0,34,35,40,60,65],[0,1,2]]
def askP254 : Ask := inspectOne 2
def judgeP254 (t : Time) : Row → Gate
  | [cash,method] => factsP254 t cash method askP254
  | _ => halt .shape
def P254 : Guard := profile axesP254 judgeP254

/-- P255. Банковский остаток не меняется от нахождения оригинала. Возможная и доказанная части оспаривания задают две границы. -/
def factsP255 (t : Time) (holder start : Nat) (q : Ask) : Gate :=
  let presumption := live t 17 && on holder
  let disputed := 120000-start
  let upper := if presumption then disputed else 90000
  let lower := if presumption && !visible t 25 then 0 else upper
  openCase (rule [left 120000 30000,least 90000 lower,least 90000 upper,diff 2 1]) q
def axesP255 : List Row := [[1],[16,18],[0],[20,24,25],[0],[0],[0,1],[30000,90000,110000]]
def askP255 : Ask := inspectTwo 1 2
def judgeP255 (t : Time) : Row → Gate
  | [holder,start] => factsP255 t holder start askP255
  | _ => halt .shape
def P255 : Guard := profile axesP255 judgeP255

/-- P256. Предоставление и при необходимости регистрация прекращают заём А и штраф. Заём Б и временная недоступность иска учитываются отдельно. -/
def factsP256 (t : Time) (delivery registration title : Nat) (q : Ask) : Gate :=
  let both := max delivery (put (on title) registration)
  let closed := live t both
  openCase (rule [due closed both,due (!closed) 90000,due (!closed) 6000,mark 90000,due (!live t 12) 90000]) q
def axesP256 : List Row := [[1],[11,15,16],[0],[30],[0],[0],[14,16],[14,16],[0,1]]
def askP256 : Ask := inspectOne 4
def judgeP256 (t : Time) : Row → Gate
  | [delivery,registration,title] => factsP256 t delivery registration title askP256
  | _ => halt .shape
def P256 : Guard := profile axesP256 judgeP256

/-- P257. Три ограничения зачёта действуют одновременно. Предыдущая оплата уменьшает исходную цену, уступленная доля проверяется самостоятельно. -/
def factsP257 (t : Time) (cap part paid : Nat) (q : Ask) : Gate :=
  openCase (settlement true true true paid part cap 50) q
def axesP257 : List Row := [[1],[20],[0],[20],[0],[0],[0,1,40,80],[25,50,60],[10,15]]
def askP257 : Ask := inspectOne 2
def judgeP257 (t : Time) : Row → Gate
  | [cap,part,paid] => factsP257 t cap part paid askP257
  | _ => halt .shape
def P257 : Guard := profile axesP257 judgeP257

/-- P258. Каждый независимый пробел о запрете допускает обе возможности. Достаточно одного установленного запрета. Повторная копия заявления не добавляет второй зачёт. -/
def factsP258 (t : Time) (statute contract : Nat) (q : Ask) : Gate :=
  let knownBan := on statute || on contract
  let tag := if knownBan then 0 else if off statute && off contract then 1 else 2
  let leaf := fun veto => rule [mark tag,due veto 70000,mark (20000+put veto 70000),balance 70000 1]
  let doc := refineFact statute (fun a => refineFact contract (fun b => leaf (a || b)))
  openCase doc (inspectOne 3) knownBan
def axesP258 : List Row := [[1],[18],[0],[20],[0],[0],[0,1,2],[0,1,2]]
def askP258 : Ask := restrict [(0,[2])] (inspectOne 3)
def judgeP258 (t : Time) : Row → Gate
  | [statute,contract] => factsP258 t statute contract askP258
  | _ => halt .shape
def P258 : Guard := profile axesP258 judgeP258

/-- P259. F23. Отдельны моменты основания, возникновения, срока, вручения и заявления. Граница основания строгая в режиме 0, включительная в 1. В режиме 2 срок проверяется к заявлению. -/
def factsP259 (t : Time) (basis opens maturity : Nat) (q : Ask) : Gate :=
  transferBook t basis opens maturity 10 20 q
def axesP259 : List Row := [[1],[20],[0],[20],[0],[0,1,2],[9,10,11],[9,10,11],[0,9,10,11,13,20,21]]
def askP259 : Ask := inspectOne 4
def judgeP259 (t : Time) : Row → Gate
  | [basis,opens,maturity] => factsP259 t basis opens maturity askP259
  | _ => halt .shape
def P259 : Guard := profile axesP259 judgeP259

/-- P260. Проверяются оба держателя долей по полному составу участников для каждой формы. Событие и получение подтверждения разведены. -/
def factsP260 (t : Time) (form fund registration : Nat) (q : Ask) : Gate :=
  consolidation t form fund registration q
def axesP260 : List Row := [[1],[12],[0],[14,15,16],[0],[0],[0,1],[0,1],[0,1]]
def askP260 : Ask := restrict [(0,[1,2])] (inspectOne 2)
def judgeP260 (t : Time) : Row → Gate
  | [form,fund,registration] => factsP260 t form fund registration askP260
  | _ => halt .shape
def P260 : Guard := profile axesP260 judgeP260

/-- P261. Замена зависит от формы и соглашения. Принятие работы, сохранение пени и отдельная охрана имеют разные основания. -/
def factsP261 (t : Time) (form keep agree : Nat) (q : Ask) : Gate :=
  let replaced := on form && on agree && live t 10
  openCase (rule [holds replaced,due (!replaced) 80000,balance (100000-20000) 1,holds (replaced && !live t 18),due (!replaced || on keep) 6000,mark 11000]) q
def axesP261 : List Row := [[1],[9,10,17,18],[0],[40],[0],[0],[0,1],[0,1],[0,1]]
def askP261 : Ask := inspectOne 3
def judgeP261 (t : Time) : Row → Gate
  | [form,keep,agree] => factsP261 t form keep agree askP261
  | _ => halt .shape
def P261 : Guard := profile axesP261 judgeP261

end Ledger
