import Conditions

/-! Условия отдельных дел. Буква t обозначает время и трактовку.
Столбцы задаются уравнениями. Принимается полный набор связанных строк. -/
namespace Ledger
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-- P112. Только часть второго платежа, уже покрытая первым, является повторной. Уведомление меняет порядок возврата. -/
def factsP112 (t : Time) (firstPaid secondPaid informed : Nat) (q : Ask) : Gate :=
  let openN := 290-firstPaid
  let excess := secondPaid-openN
  let overlap := min firstPaid excess
  openCase (rule [least secondPaid openN,balance secondPaid 0,usedUp 1 firstPaid,due (off informed) overlap,holds (on informed && overlap != 0),balance openN 0]) q
def axesP112 : List Row := [[1],[3],[0],[3],[0],[0],[0,80,290],[0,200,290,310],[0,1]]
def askP112 : Ask := inspectOne 3
def judgeP112 (t : Time) : Row → Gate
  | [firstPaid,secondPaid,informed] => factsP112 t firstPaid secondPaid informed askP112
  | _ => halt .shape
def P112 : Guard := wider axesP112 6 (fun x => between 0 x 290) judgeP112

/-- P113. При переходе через ликвидацию сопоставляются иск, его адресат и покрытая сумма. Равные даты оставляют пробел лишь при ненулевом интересе. -/
def factsP113 (t : Time) (paid filed amount proper : Nat) (q : Ask) : Gate :=
  let insured := min 1400 (2100-paid)
  let relevant := on proper && min amount insured > 0
  let earlier := relevant && before filed 6
  openCase (rule [least 1400 (2100-paid),usedUp 0 (put earlier amount),holds (relevant && filed == 6)]) q
def axesP113 : List Row := [[1],[8],[0],[8],[0],[0],[500,1200,2100],[5,6,7],[500,1400],[0,1]]
def askP113 : Ask := restrict [(2,[1])] (inspectOne 1)
def judgeP113 (t : Time) : Row → Gate
  | [paid,filed,amount,proper] => factsP113 t paid filed amount proper askP113
  | _ => halt .shape
def P113 : Guard := profile axesP113 judgeP113

/-- P114. Для согласия на изменение нужны и видимость документа, и действие в периоде расчёта. -/
def factsP114 (t : Time) (revised notified fromDay : Nat) (q : Ask) : Gate :=
  let price := if live t 4 then revised else 100
  let assent := visible t notified && live t fromDay
  openCase (rule [mark price,usedUp 0 (if assent then price else 100),diff 0 1]) q
def axesP114 : List Row := [[1],[3,5],[0],[6,7],[0],[0],[80,100,150],[5,6,7,8],[4,6]]
def askP114 : Ask := inspectOne 1
def judgeP114 (t : Time) : Row → Gate
  | [revised,notified,fromDay] => factsP114 t revised notified fromDay askP114
  | _ => halt .shape
def P114 : Guard := profile axesP114 judgeP114

/-- P115. Замена должника и срок для согласия начинаются разными событиями. Проверяется именно личность преемника. -/
def factsP115 (t : Time) (party consent notice : Nat) (q : Ask) : Gate :=
  let changed := live t 3
  let limit := if on notice then min t.cut 6 else t.cut
  let confirmed := party == 2 && atMost consent limit
  let active := !changed || confirmed
  let waiting := !active && (off notice || !live t 7)
  openCase (rule [mark (1+bit changed),mark (bit active + put waiting 2),due active 70]) q
def axesP115 : List Row := [[1],[2,6,7],[0],[8],[0],[0],[2,3],[6,7],[0,1]]
def askP115 : Ask := inspectOne 0
def judgeP115 (t : Time) : Row → Gate
  | [party,consent,notice] => factsP115 t party consent notice askP115
  | _ => halt .shape
def P115 : Guard := profile axesP115 judgeP115

/-- P116. Смерть, реорганизация и перевод имеют разные последствия для должника и поручителя. Расходы массы уменьшают только доступное наследство. -/
def factsP116 (t : Time) (kind personal prior : Nat) (q : Ask) : Gate :=
  let change := live t 3
  let inherited := change && kind == 1
  let extinct := inherited && on personal
  let transfer := change && kind == 3
  let pending := transfer && !live t 7
  let active := !(extinct || transfer)
  let assets := if inherited then 40-prior else 70
  openCase (rule [mark (1+bit change),mark (bit active + put pending 2),due active 70,due (!extinct) assets]) q
def axesP116 : List Row := [[1],[2,6,7],[0],[7],[0],[0],[1,2,3],[0,1],[0,10]]
def askP116 : Ask := restrict [(1,[2])] (inspectOne 2)
def judgeP116 (t : Time) : Row → Gate
  | [kind,personal,prior] => factsP116 t kind personal prior askP116
  | _ => halt .shape
def P116 : Guard := profile axesP116 judgeP116

/-- P117. Отказ по предложению участника за взнос 7 проверяется на дату среза и отдельно на день 9. -/
def factsP117 (t : Time) (actor payee offered item : Nat) (q : Ask) : Gate :=
  let qualifying := [1,3].contains actor && payee == 2 && offered == 70 && item == 7
  let discharged := qualifying && live t 5
  openCase (rule [holds discharged,due (!discharged) 70,holds qualifying]) q
def axesP117 : List Row := [[1],[4,5,9],[0],[9],[0],[0],[1,3,4],[2,3],[69,70],[7,8]]
def askP117 : Ask := inspectOne 0
def judgeP117 (t : Time) : Row → Gate
  | [actor,payee,offered,item] => factsP117 t actor payee offered item askP117
  | _ => halt .shape
def P117 : Guard := profile axesP117 judgeP117

/-- P118. Отдельно определяются календарная годовщина и перенос 28 февраля при закрытии. Отсчёт от начала 2024 года. -/
def factsP118 (t : Time) (fixedDate closed filed court : Nat) (q : Ask) : Gate :=
  let anniversary := 366 + (if on fixedDate then 31+27 else 365)
  let endDay := anniversary + put (on fixedDate && on closed) 1
  openCase (rule [mark endDay,left 2 fixedDate,holds (on court && atMost filed endDay)]) q
def axesP118 : List Row := [[1],[740],[0],[740],[0],[0],[0,1],[0,1],[424,425,731,732],[0,1]]
def askP118 : Ask := inspectOne 0
def judgeP118 (t : Time) : Row → Gate
  | [fixedDate,closed,filed,court] => factsP118 t fixedDate closed filed court askP118
  | _ => halt .shape
def P118 : Guard := profile axesP118 judgeP118

/-- P119. Смена лимита в день 16. Условное измерение не подменяет фактически имеющиеся сведения. -/
def factsP119 (t : Time) (supplied measured hypothetical : Nat) (q : Ask) : Gate :=
  let indexed := live t 16
  let known := !indexed || on measured
  let ceiling := if indexed then 400 else 300
  let basis := put indexed (if known then supplied else hypothetical)
  openCase (rule [holds known,left (put known ceiling) basis,left ceiling basis]) q
def axesP119 : List Row := [[1],[15,16],[0],[16],[0],[0],[80,400,500],[0,1],[20,90,100]]
def askP119 : Ask := restrict [(0,[0])] (inspectOne 1)
def judgeP119 (t : Time) : Row → Gate
  | [supplied,measured,hypothetical] => factsP119 t supplied measured hypothetical askP119
  | _ => halt .shape
def P119 : Guard := profile axesP119 judgeP119

/-- P120. Письменный носитель и восстановимость проверяются до удостоверения происхождения. -/
def factsP120 (t : Time) (medium readable authentic : Nat) (q : Ask) : Gate :=
  let document := medium != 0 && on readable
  let outcome := if !document then 2 else if on authentic then 1 else 3
  openCase (rule [mark outcome,due (document && on authentic) 400]) q
def axesP120 : List Row := [[1],[16],[0],[16],[0],[0],[0,1,2],[0,1],[0,1]]
def askP120 : Ask := inspectOne 1
def judgeP120 (t : Time) : Row → Gate
  | [medium,readable,authentic] => factsP120 t medium readable authentic askP120
  | _ => halt .shape
def P120 : Guard := profile axesP120 judgeP120

/-- P121. Классификация лица определяет путь проверки. Сумма относится к договору поручительства только при совпадении долга. -/
def factsP121 (t : Time) (person signed linked principal : Nat) (q : Ask) : Gate :=
  let surety := off person
  let bound := surety && on signed && on linked
  let failure := if !surety then 4 else if off linked then 3 else 2
  openCase (rule [mark (2-bit surety),mark (if bound then 1 else failure),least principal (put bound 400)]) q
def axesP121 : List Row := [[1],[14],[0],[14],[0],[0],[0,1,2],[0,1],[0,1],[0,290,420]]
def askP121 : Ask := inspectOne 0
def judgeP121 (t : Time) : Row → Gate
  | [person,signed,linked,principal] => factsP121 t person signed linked principal askP121
  | _ => halt .shape
def P121 : Guard := profile axesP121 judgeP121

end Ledger
