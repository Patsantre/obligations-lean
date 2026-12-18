import Conditions

/-! Условия отдельных дел. Буква t обозначает время и трактовку.
Столбцы задаются уравнениями. Принимается полный набор связанных строк. -/
namespace Ledger
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-- P122. Проверяются восемь реквизитов и раздельность сторон. Иное событие закрывает данный вызов при надлежащем документе. -/
def factsP122 (t : Time) (change : Nat) (q : Ask) : Gate :=
  let violation := ([1,2,3,4,5,6,7,8,9].find? (· == change)).getD 0
  openCase (rule [holds (off violation),mark violation,due (off violation && change != 10) 400]) q
def axesP122 : List Row := [[1],[16],[0],[16],[0],[0],[0,1,2,3,4,5,6,7,8,9,10]]
def askP122 : Ask := inspectOne 1
def judgeP122 (t : Time) : Row → Gate
  | [change] => factsP122 t change askP122
  | _ => halt .shape
def P122 : Guard := profile axesP122 judgeP122

/-- P123. Вызов должен иметь согласованный предмет. Применимость обычного механизма к иному предмету оценивается отдельно. -/
def factsP123 (t : Time) (asset ordinary same : Nat) (q : Ask) : Gate :=
  let called := put (on same) asset
  let failed := called != asset
  let accepted := off asset || on ordinary
  let status := if failed then 3 else if accepted then 1 else 2
  openCase (rule [mark status,mark asset,least (put (status == 1) 500) 400]) q
def axesP123 : List Row := [[1],[16],[0],[16],[0],[0],[0,1,2,3],[0,1],[0,1]]
def askP123 : Ask := inspectOne 0
def judgeP123 (t : Time) : Row → Gate
  | [asset,ordinary,same] => factsP123 t asset ordinary same askP123
  | _ => halt .shape
def P123 : Guard := profile axesP123 judgeP123

/-- P124. Возврат и вознаграждение адресованы разным лицам. Только указанный индекс ограничивает вызов банка. -/
def factsP124 (t : Time) (refunded fee duty external : Nat) (q : Ask) : Gate :=
  let advance := put (on duty) 10
  openCase (rule [holds (duty == 2),left advance refunded,mark fee,least 20 (25-external)]) q
def axesP124 : List Row := [[1],[15],[0],[15],[0],[0],[0,4,10],[3,8],[0,1,2],[4,8,25]]
def askP124 : Ask := inspectOne 3
def judgeP124 (t : Time) : Row → Gate
  | [refunded,fee,duty,external] => factsP124 t refunded fee duty external askP124
  | _ => halt .shape
def P124 : Guard := profile axesP124 judgeP124

/-- P125. Документ из иного соглашения не является условием выплаты. При отсутствии записи важна полнота журнала. -/
def factsP125 (t : Time) (named arrived other complete : Nat) (q : Ask) : Gate :=
  let met := off named || between 1 arrived 14
  let unverified := off arrived && before complete 14
  openCase (rule [mark (if met then 1 else 2 + bit unverified),due met 400]) q
def axesP125 : List Row := [[1],[16],[0],[16],[0],[0],[0,1],[0,14,15],[0,1],[13,16]]
def askP125 : Ask := restrict [(0,[3])] (inspectOne 1)
def judgeP125 (t : Time) : Row → Gate
  | [named,arrived,other,complete] => factsP125 t named arrived other complete askP125
  | _ => halt .shape
def P125 : Guard := wider axesP125 7 (fun x => between 0 x 16) judgeP125

/-- P126. Самостоятельное разрешение либо соглашение по нужной паре к дате 16. Зачёт проводится один раз. -/
def factsP126 (t : Time) (direct start samePerson sameDebt : Nat) (q : Ask) : Gate :=
  let joined := on samePerson && on sameDebt && between 1 start 16
  let authorized := on direct || joined
  openCase (rule [holds authorized,triggered 0 25,balance 400 1,balance 25 1]) q
def axesP126 : List Row := [[1],[18],[0],[18],[0],[0],[0,1],[0,16,17],[0,1],[0,1]]
def askP126 : Ask := inspectOne 1
def judgeP126 (t : Time) : Row → Gate
  | [direct,start,samePerson,sameDebt] => factsP126 t direct start samePerson sameDebt askP126
  | _ => halt .shape
def P126 : Guard := profile axesP126 judgeP126

/-- P127. Право на отзыв и письменный способ сообщения проверяются последовательно. -/
def factsP127 (t : Time) (power medium : Nat) (q : Ask) : Gate :=
  let effective := on power && medium != 0
  openCase (rule [mark (bit (on power)+put effective 2),holds (!effective),triggered 1 400]) q
def axesP127 : List Row := [[1],[13],[0],[13],[0],[0],[0,1,2],[0,1,2]]
def askP127 : Ask := inspectOne 1
def judgeP127 (t : Time) : Row → Gate
  | [power,medium] => factsP127 t power medium askP127
  | _ => halt .shape
def P127 : Guard := profile axesP127 judgeP127

/-- P128. Для специального канала недостаточно электронного носителя. Согласие проверяется после надлежащей формы. -/
def factsP128 (t : Time) (form medium waiting : Nat) (q : Ask) : Gate :=
  let compatible := if form == 2 then off medium else form < 2 && medium != 0
  let received := compatible && off waiting
  openCase (rule [mark (1+bit compatible+bit received),holds (!received)]) q
def axesP128 : List Row := [[1],[13],[0],[13],[0],[0],[0,1,2,3],[0,1,2],[0,1]]
def askP128 : Ask := inspectOne 1
def judgeP128 (t : Time) : Row → Gate
  | [form,medium,waiting] => factsP128 t form medium waiting askP128
  | _ => halt .shape
def P128 : Guard := profile axesP128 judgeP128

/-- P129. Эффект отзыва внешне и внутри определяется своими событиями с учётом порядка в дне. -/
def factsP129 (t : Time) (medium assent slot : Nat) (q : Ask) : Gate :=
  let reachedDay := fun (d : Nat) => before d t.cut || (t.cut == d && atMost 2 slot)
  let outside := medium != 0 && reachedDay (13+assent)
  let inside := outside && reachedDay 15
  openCase (rule [holds (!outside),holds (!inside),triggered 0 400]) q
def axesP129 : List Row := [[1],[13,14,15],[0],[15],[0],[0],[0,1,2],[0,1],[1,2]]
def askP129 : Ask := inspectOne 2
def judgeP129 (t : Time) : Row → Gate
  | [medium,assent,slot] => factsP129 t medium assent slot askP129
  | _ => halt .shape
def P129 : Guard := profile axesP129 judgeP129

/-- P130. Пределы на одну дату зависят от доступности двух согласий. Размер непокрытого платежа проверяется по обоим пределам. -/
def factsP130 (t : Time) (retro tick : Nat) (q : Ask) : Gate :=
  let known := fun (d : Nat) => before d t.seen || (d == t.seen && tick ≥ 2)
  let beneficiary := live t 14 && known 14
  let authority := known 15 && (on retro || live t 15)
  let limit := fun (approved : Bool) => mark (400 + put approved 200)
  openCase (rule [limit beneficiary,limit (beneficiary && authority),fun r => .excess (min 500 (r.getD 0 0)) (r.getD 1 0)]) q
def axesP130 : List Row := [[1],[13,14,15],[0],[14,15],[0],[0],[0,1],[1,2]]
def askP130 : Ask := inspectOne 2
def judgeP130 (t : Time) : Row → Gate
  | [retro,tick] => factsP130 t retro tick askP130
  | _ => halt .shape
def P130 : Guard := profile axesP130 judgeP130

/-- P131. Конкретная гарантия передаётся во второй момент только вместе с основным правом к тому же приобретателю. -/
def factsP131 (t : Time) (clause approved ceded buyer key : Nat) (q : Ask) : Gate :=
  let linked := on buyer && ceded == 2
  let defects := [(off key,5),(!linked,3),(off clause,4),(on clause && before 2 approved,2)]
  let reason := ((defects.find? Prod.fst).map Prod.snd).getD 1
  openCase (rule [mark reason,tie 0 (fun r => .state (on r))]) q
def axesP131 : List Row := [[1],[14],[0],[14],[0],[0],[0,1,2],[1,2,3],[1,2],[0,1],[0,1]]
def askP131 : Ask := inspectOne 1
def judgeP131 (t : Time) : Row → Gate
  | [clause,approved,ceded,buyer,key] => factsP131 t clause approved ceded buyer key askP131
  | _ => halt .shape
def P131 : Guard := profile axesP131 judgeP131

/-- P132. Требование пары для каждого шага сильнее локальной проверки. Сохраняются обе оценки, порядок и конечный участник. -/
def factsP132 (t : Time) (moves transfers ordered : Nat) (q : Ask) : Gate :=
  let ledger := List.range moves
  let trace := List.range transfers
  let ambiguity := off ordered && ledger.length > 1
  let localOK := !ambiguity && trace.all (fun i => ledger.any (fun j => i%2 == j%2))
  let joint := !ambiguity && trace.all (fun i => (ledger.get? i) == some i)
  let status := if ambiguity then 4 else if !localOK then 3 else if joint then 1 else 2
  openCase (rule [holds localOK,mark status,mark (if joint then trace.foldl (fun owner _ => 1-owner) 0 else 2)]) q
def axesP132 : List Row := [[1],[14],[0],[14],[0],[0],[0,1,2,3],[1,2,3],[0,1]]
def askP132 : Ask := restrict [(1,[2,3,4])] (inspectOne 2)
def judgeP132 (t : Time) : Row → Gate
  | [moves,transfers,ordered] => factsP132 t moves transfers ordered askP132
  | _ => halt .shape
def P132 : Guard := profile axesP132 judgeP132

end Ledger
