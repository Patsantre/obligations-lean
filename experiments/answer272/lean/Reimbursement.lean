import Conditions

/-! Условия отдельных дел. Буква t обозначает время и трактовку.
Столбцы задаются уравнениями. Принимается полный набор связанных строк. -/
namespace Ledger
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-- P143. Для суммы нужны управомоченное лицо, неправомерность и причинная связь. Отсутствие связи или статуса разрешает вопрос и при споре о паузе. -/
def factsP143 (t : Time) (grounds who cause loss : Nat) (q : Ask) : Gate :=
  let person := on who || who == 3
  let claim := person && off grounds && on cause
  let uncertain := person && off grounds && cause == 2
  let route := bit claim + put uncertain 2 + put (person && cause != 0 && grounds == 2) 3
  openCase (rule [mark route,due claim who,due claim loss]) q
def axesP143 : List Row := [[1],[42],[0],[42],[0],[0],[0,1,2],[0,1,3],[0,1,2],[7,20]]
def askP143 : Ask := restrict [(0,[2,3])] (inspectOne 2)
def judgeP143 (t : Time) : Row → Gate
  | [grounds,who,cause,loss] => factsP143 t grounds who cause loss askP143
  | _ => halt .shape
def P143 : Guard := profile axesP143 judgeP143

/-- P144. Пропуск предела самостоятельный. Для квитанции дня 41 без внутридневного порядка нужны обе версии остатка. -/
def factsP144 (t : Time) (paid slot : Nat) (q : Ask) : Gate :=
  let after := fun amount => rule [due (before amount 17) 5,left 17 amount,zero]
  openCase (if before slot 5 then rule [mark 3,zero,zero] else if !live t 41 then rule [mark 2,zero,mark 17] else if t.cut == 41 && paid != 0 then join (after paid) (after 0) else after paid) q
def axesP144 : List Row := [[1],[40,41,42],[0],[42],[0],[0],[0,9,17,18],[4,5]]
def askP144 : Ask := inspectOne 1
def judgeP144 (t : Time) : Row → Gate
  | [paid,slot] => factsP144 t paid slot askP144
  | _ => halt .shape
def P144 : Guard := wider axesP144 6 (fun _ => true) judgeP144

/-- P145. В общий лимит входят два списания. Текущая квитанция погашает этот вызов только при совпадении реквизитов. -/
def factsP145 (t : Time) (request paid other correct : Nat) (q : Ask) : Gate :=
  let applied := put (on correct) paid
  openCase (rule [left 400 (applied+other),left request applied,fun r => .bound (r.getD 0 0) (r.getD 1 0),diff 0 2]) q
def axesP145 : List Row := [[1],[17],[0],[17],[0],[0],[40,200,300],[0,40],[0,150,360],[0,1]]
def askP145 : Ask := inspectOne 3
def judgeP145 (t : Time) : Row → Gate
  | [request,paid,other,correct] => factsP145 t request paid other correct askP145
  | _ => halt .shape
def P145 : Guard := profile axesP145 judgeP145

/-- P146. Однократное покрытие одних потерь. Нерешённый вопрос об умысле существен только при действующем меньшем пределе. -/
def factsP146 (t : Time) (room conduct delay clause : Nat) (q : Ask) : Gate :=
  let exposureN := max 8 delay + 3
  let effective := on clause && before room exposureN
  let known := !effective || conduct != 3
  let capped := effective && off conduct
  let high := if capped then room else exposureN
  openCase (rule [mark exposureN,holds known,least high (put known exposureN),due capped (exposureN-room)]) q
def axesP146 : List Row := [[1],[20],[0],[20],[0],[0],[10,15,20],[0,1,2,3],[4,12],[0,1]]
def askP146 : Ask := restrict [(1,[0])] (inspectOne 2)
def judgeP146 (t : Time) : Row → Gate
  | [room,conduct,delay,clause] => factsP146 t room conduct delay clause askP146
  | _ => halt .shape
def P146 : Guard := profile axesP146 judgeP146

/-- P147. Для прекращения платёж должен исчерпать лимит. Возможность совпадения событий не равна доказанному совпадению. Доступ касается нового вызова. -/
def factsP147 (t : Time) (qty day slot : Nat) (q : Ask) : Gate :=
  let paid := live t day && qty == 400
  let early := paid && before day 21
  let edge := paid && day == 21
  let expired := live t 21 && !early
  openCase (rule [holds (early || (edge && slot != 1)),holds expired,holds (early || (edge && off slot)),tie 1 Term.recorded,holds (!paid && !live t 21)]) q
def axesP147 : List Row := [[1],[20,22],[0],[22],[0],[0],[399,400],[20,21,22],[0,1,9]]
def askP147 : Ask := inspectOne 4
def judgeP147 (t : Time) : Row → Gate
  | [qty,day,slot] => factsP147 t qty day slot askP147
  | _ => halt .shape
def P147 : Guard := profile axesP147 judgeP147

/-- P148. Эквивалент предполагается отдельно разрешённым для каждого основания. Первое завершённое основание сохраняется после истечения срока. Срез берётся в момент 2. -/
def factsP148 (t : Time) (act item : Nat) (q : Ask) : Gate :=
  let returned := live t 15 && (item == 2 || item == 3)
  let arrived := (on act && live t 14) || (act == 2 && live t 15)
  let reason := if arrived && returned then act else put (live t 21) 3
  openCase (rule [holds (off reason),holds returned,holds (arrived && !returned),mark reason]) q
def axesP148 : List Row := [[1],[14,16,21],[0],[21],[0],[0],[0,1,2],[0,1,2,3]]
def askP148 : Ask := inspectOne 0
def judgeP148 (t : Time) : Row → Gate
  | [act,item] => factsP148 t act item askP148
  | _ => halt .shape
def P148 : Guard := profile axesP148 judgeP148

/-- P149. Извещение о прекращении подтверждает знание при наличии содержания. Направление и получение адресатом разделены. -/
def factsP149 (t : Time) (evidence sent principal content arrival : Nat) (q : Ask) : Gate :=
  let message := on sent && on content
  let knows := on evidence || message
  let delivered := message && on principal
  openCase (rule [holds knows,holds delivered,holds (knows && (!delivered || before 2 arrival))]) q
def axesP149 : List Row := [[1],[21],[0],[21],[0],[0],[0,1],[0,1],[0,1],[0,1],[2,3]]
def askP149 : Ask := inspectOne 2
def judgeP149 (t : Time) : Row → Gate
  | [evidence,sent,principal,content,arrival] => factsP149 t evidence sent principal content arrival askP149
  | _ => halt .shape
def P149 : Guard := profile axesP149 judgeP149

/-- P150. Из 130 надлежащая часть равна 90. Для излишка согласие и предел оговорки покрывают пересекающиеся суммы один раз. -/
def factsP150 (t : Time) (cap permission credit : Nat) (q : Ask) : Gate :=
  let add := min 130 permission - 90
  openCase (rule [due (on credit) 90,least cap 40,balance add 1,fun r => .recorded (r.foldl Nat.add 0),balance 130 3]) q
def axesP150 : List Row := [[1],[20],[0],[20],[0],[0],[0,15,40,45],[90,100,115],[0,1]]
def askP150 : Ask := inspectOne 3
def judgeP150 (t : Time) : Row → Gate
  | [cap,permission,credit] => factsP150 t cap permission credit askP150
  | _ => halt .shape
def P150 : Guard := profile axesP150 judgeP150

/-- P151. Выплата разбита на надлежащую и дополнительно разрешённую части. Остаток остаётся у банка. -/
def factsP151 (t : Time) (requested paid allowed : Nat) (q : Ask) : Gate :=
  openCase (rule [least requested paid,balance (min paid allowed) 0,total 0 1,balance paid 2]) q
def axesP151 : List Row := [[1],[20],[0],[20],[0],[0],[0,90,130],[0,70,130],[60,110,160]]
def askP151 : Ask := inspectOne 3
def judgeP151 (t : Time) : Row → Gate
  | [requested,paid,allowed] => factsP151 t requested paid allowed askP151
  | _ => halt .shape
def P151 : Guard := profile axesP151 judgeP151

/-- P152. Назначение платежа и обеспечение оцениваются на день 1 при разном объёме сведений. Установленная воля имеет приоритет. -/
def factsP152 (t : Time) (textFact finding : Nat) (q : Ask) : Gate :=
  let deposit := (visible t 3 && finding == 2) || (t.seen == 2 && textFact == 2)
  openCase (rule [mark (1 + bit deposit),holds deposit,triggered 1 50]) q
def axesP152 : List Row := [[1],[1],[0],[1,2,3],[0],[0],[0,1,2],[0,1,2]]
def askP152 : Ask := inspectOne 0
def judgeP152 (t : Time) : Row → Gate
  | [textFact,finding] => factsP152 t textFact finding askP152
  | _ => halt .shape
def P152 : Guard := profile axesP152 judgeP152

/-- P153. Доступность текста отлична от независимого доказательства назначения. Пробел формы не исчезает от такого доказательства. -/
def factsP153 (t : Time) (writtenDay independent : Nat) (q : Ask) : Gate :=
  let written := visible t writtenDay
  openCase (rule [holds written,mark (1 + bit (written || on independent)),holds (on independent && !written)]) q
def axesP153 : List Row := [[1],[1],[0],[1,2],[0],[0],[1,2,3],[0,1]]
def askP153 : Ask := inspectOne 0
def judgeP153 (t : Time) : Row → Gate
  | [writtenDay,independent] => factsP153 t writtenDay independent askP153
  | _ => halt .shape
def P153 : Guard := profile axesP153 judgeP153

/-- P154. Сумма относится к данному договору по тождеству ключа. Зачёт в цену однократный. Без платежа нет обеспечительной части. -/
def factsP154 (t : Time) (amount purpose key : Nat) (q : Ask) : Gate :=
  let linked := on key && amount != 0
  openCase (rule [due linked (1+bit (purpose == 2)),left 100 (put linked amount),due (linked && purpose == 2) amount]) q
def axesP154 : List Row := [[1],[1],[0],[1],[0],[0],[0,1,50,100],[0,1,2],[0,1]]
def askP154 : Ask := inspectOne 2
def judgeP154 (t : Time) : Row → Gate
  | [amount,purpose,key] => factsP154 t amount purpose key askP154
  | _ => halt .shape
def P154 : Guard := profile axesP154 judgeP154

end Ledger
