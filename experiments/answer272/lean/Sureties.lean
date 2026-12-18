import Conditions

/-! Условия отдельных дел. Буква t обозначает время и трактовку.
Столбцы задаются уравнениями. Принимается полный набор связанных строк. -/
namespace Ledger
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-- P098. Портфель ограничен суммой двух долгов. Для общей оговорки нужны письменность, деловой статус и положительный предел. -/
def factsP098 (t : Time) (written business cap : Nat) (q : Ask) : Gate :=
  let enough := on business && cap != 0
  let reason := if off written then 1 else put (!enough) 5
  openCase (exposure reason (min cap (70+80))) q
def axesP098 : List Row := [[1],[20],[0],[20],[0],[0],[0,1],[0,1],[0,80,90,160]]
def askP098 : Ask := inspectOne 0
def judgeP098 (t : Time) : Row → Gate
  | [written,business,cap] => factsP098 t written business cap askP098
  | _ => halt .shape
def P098 : Guard := profile axesP098 judgeP098

/-- P099. Солидарный путь ограничен остатком. Субсидиарный требует отказа или истечения срока и исчерпания прямой части. -/
def factsP099 (t : Time) (response direct paid : Nat) (q : Ask) : Gate :=
  let openAmt := 70-paid
  let obstacle := if before response 2 then openAmt else direct
  openCase (rule [left 70 paid,pay 0 obstacle,fun r => .state (r.get? 0 == r.get? 1)]) q
def axesP099 : List Row := [[1],[20],[0],[20],[0],[0],[0,1,2,3],[0,20,70],[0,30,70]]
def askP099 : Ask := inspectOne 1
def judgeP099 (t : Time) : Row → Gate
  | [response,direct,paid] => factsP099 t response direct paid askP099
  | _ => halt .shape
def P099 : Guard := profile axesP099 judgeP099

/-- P100. Одна квитанция уменьшает первый долг и лишь при соответствующем основании общий предел. Второй долг не меняется. -/
def factsP100 (t : Time) (amount covered paymentDay : Nat) (q : Ask) : Gate :=
  let counted := put (live t paymentDay) amount
  let available := put (on covered) counted
  let debit := 70-counted+80
  openCase (rule [left 90 available,mark debit,fun r => .bound (r.getD 0 0) (r.getD 1 0),diff 1 2]) q
def axesP100 : List Row := [[1],[5,6],[0],[10],[0],[0],[0,30,70],[0,1],[4,6]]
def askP100 : Ask := inspectOne 2
def judgeP100 (t : Time) : Row → Gate
  | [amount,covered,paymentDay] => factsP100 t amount covered paymentDay askP100
  | _ => halt .shape
def P100 : Guard := profile axesP100 judgeP100

/-- P101. Перераспределение возможно лишь при полном внешнем покрытии. Обе стороны проверяются относительно одной конечной доли. -/
def factsP101 (t : Time) (finalPaid quota transferred : Nat) (q : Ask) : Gate :=
  let closed := 20+60+finalPaid == 100
  let allowed := closed && atMost transferred (60-quota)
  openCase (rule [holds closed,holds allowed,left (put allowed (60-quota)) transferred,over (put allowed quota) 60,left 100 (20+60+finalPaid)]) q
def axesP101 : List Row := [[1],[20],[0],[20],[0],[0],[19,20],[40,60,65],[0,10,20,21]]
def askP101 : Ask := restrict [(1,[0])] (inspectOne 2)
def judgeP101 (t : Time) : Row → Gate
  | [finalPaid,quota,transferred] => factsP101 t finalPaid quota transferred askP101
  | _ => halt .shape
def P101 : Guard := profile axesP101 judgeP101

/-- P102. Утрата ограничена разницей двух чистых покрытий в пределах 70. У гражданина отказ не исключает защиту. -/
def factsP102 (t : Time) (proceeds fault reliance citizen waiver : Nat) (q : Ask) : Gate :=
  let lost := 70 - min 70 (proceeds-20)
  let effectiveShare := on fault && on reliance && (on citizen || off waiver)
  openCase (rule [due effectiveShare lost,balance 70 0,total 0 1]) q
def axesP102 : List Row := [[1],[20],[0],[20],[0],[0],[20,50,90],[0,1],[0,1],[0,1],[0,1]]
def askP102 : Ask := inspectOne 0
def judgeP102 (t : Time) : Row → Gate
  | [proceeds,fault,reliance,citizen,waiver] => factsP102 t proceeds fault reliance citizen waiver askP102
  | _ => halt .shape
def P102 : Guard := profile axesP102 judgeP102

/-- P103. Заявление поручителя самостоятельно ограничивает взыскание. Позиция должника не восполняет его. -/
def factsP103 (t : Time) (statement pleaded : Nat) (q : Ask) : Gate :=
  openCase (rule [holds (on pleaded),due (off pleaded) 70,balance 70 1]) q
def axesP103 : List Row := [[1],[20],[0],[20],[0],[0],[0,1,2],[0,1]]
def askP103 : Ask := inspectOne 1
def judgeP103 (t : Time) : Row → Gate
  | [statement,pleaded] => factsP103 t statement pleaded askP103
  | _ => halt .shape
def P103 : Guard := profile axesP103 judgeP103

/-- P104. Все способы распределить общий зачёт между двумя созревшими долгами при исчерпании доступной суммы. -/
def factsP104 (t : Time) (a b credit : Nat) (q : Ask) : Gate :=
  openCase (offsets a b credit) q
def axesP104 : List Row := [[1],[20],[0],[20],[0],[0],[0,1,3],[1,4],[0,1,2,7,8]]
def askP104 : Ask := inspectOne 2
def judgeP104 (t : Time) : Row → Gate
  | [a,b,credit] => factsP104 t a b credit askP104
  | _ => halt .shape
def P104 : Guard := wider axesP104 6 (fun x => between 0 x 4) judgeP104

/-- P105. Выплаченное делится на переход и собственный риск. Та же сумма перехода уменьшает свободное наследство. -/
def factsP105 (t : Time) (paid gross prior : Nat) (q : Ask) : Gate :=
  let estate := gross-prior
  openCase (rule [least paid estate,balance paid 0,balance estate 0]) q
def axesP105 : List Row := [[1],[20],[0],[20],[0],[0],[0,20,50],[40,50],[0,15,40]]
def askP105 : Ask := inspectOne 1
def judgeP105 (t : Time) : Row → Gate
  | [paid,gross,prior] => factsP105 t paid gross prior askP105
  | _ => halt .shape
def P105 : Guard := profile axesP105 judgeP105

/-- P106. Приоритет собственных пяти заменяется лишь в режиме соглашения. Обе выдачи ограничены собственными остатками. -/
def factsP106 (t : Time) (net reserved : Nat) (q : Ask) : Gate :=
  let cash := min 10 net
  let junior := if off t.mode then net-5 else reserved
  let effectiveShare := if off t.mode then min 5 junior else junior
  let ok := atMost effectiveShare (min 5 cash) && atMost (cash-effectiveShare) 5
  let effective := put ok cash
  let limit := put ok 5
  openCase (rule [holds ok,left effective effectiveShare,balance effective 1,balance limit 1,balance limit 2,over (put ok net) 10]) q
def axesP106 : List Row := [[1],[20],[0],[20],[0],[0,1],[5,6,12],[0,1,3,6]]
def askP106 : Ask := restrict [(0,[0])] (inspectOne 1)
def judgeP106 (t : Time) : Row → Gate
  | [net,reserved] => factsP106 t net reserved askP106
  | _ => halt .shape
def P106 : Guard := profile axesP106 judgeP106

/-- P107. Самостоятельное возражение поручителя сохраняется. Оговорка отдельно оценивается по действительности. -/
def factsP107 (t : Time) (ban missing waived : Nat) (q : Ask) : Gate :=
  openCase (rule [holds (on ban),left 70 missing,balance 70 1]) q
def axesP107 : List Row := [[1],[20],[0],[20],[0],[0],[0,1],[0,30,70],[0,1]]
def askP107 : Ask := inspectOne 1
def judgeP107 (t : Time) : Row → Gate
  | [ban,missing,waived] => factsP107 t ban missing waived askP107
  | _ => halt .shape
def P107 : Guard := profile axesP107 judgeP107

/-- P108. Связь процентов с той же выплатой обязательна. Без округления отдельно отмечается нецелое начисление. -/
def factsP108 (t : Time) (charge same : Nat) (q : Ask) : Gate :=
  let base := put (live t 2) (3600+put (on same) charge)
  let numerator := base*(t.cut-2)
  let exactN := numerator % 3650 == 0
  openCase (rule [mark base,mark (1+bit (!exactN)),share (put exactN numerator) 3650]) q
def axesP108 : List Row := [[1],[1,2,3,4],[0],[4],[0],[0],[0,50],[0,1]]
def askP108 : Ask := inspectOne 0
def judgeP108 (t : Time) : Row → Gate
  | [charge,same] => factsP108 t charge same askP108
  | _ => halt .shape
def P108 : Guard := profile axesP108 judgeP108

/-- P109. Передача документов и передача обеспечительных прав проверяются по двум независимым пределам одной выплаты. -/
def factsP109 (t : Time) (docs rights secured : Nat) (q : Ask) : Gate :=
  let amount := put (live t 2) (3600+50)
  let cover := put (on secured) amount
  if docs > amount || rights > cover then halt .posting
  else openCase (rule [mark amount,pay 0 docs,left cover rights]) q
def axesP109 : List Row := [[1],[1,3],[0],[3],[0],[0],[0,3600,3650],[0,3600,3650],[0,1]]
def askP109 : Ask := inspectOne 0
def judgeP109 (t : Time) : Row → Gate
  | [docs,rights,secured] => factsP109 t docs rights secured askP109
  | _ => halt .shape
def P109 : Guard := profile axesP109 judgeP109

/-- P110. Внутренняя оговорка заменяет общую сумму. До выплаты поручителя самостоятельное требование не установлено. -/
def factsP110 (t : Time) (special fixed dueDay loss : Nat) (q : Ask) : Gate :=
  let normal := put (live t dueDay) (3600+5+loss)
  let amount := if on special then fixed else normal
  openCase (rule [due (live t 2) 3600,due (live t 2) amount,positive 1]) q
def axesP110 : List Row := [[1],[1,4],[0],[4],[0],[0],[0,1],[0,800],[3,5],[0,10,50]]
def askP110 : Ask := inspectOne 1
def judgeP110 (t : Time) : Row → Gate
  | [special,fixed,dueDay,loss] => factsP110 t special fixed dueDay loss askP110
  | _ => halt .shape
def P110 : Guard := profile axesP110 judgeP110

/-- P111. F10. В одном ответе две реконструкции конкуренции упущений. Не утрачивается различие извещения и доказательства. -/
def factsP111 (t : Time) (notice proof silence agreement : Nat) (q : Ask) : Gate :=
  let timely := atMost notice 5
  let supported := atMost proof 5
  let clause := on agreement
  let firstReading := clause || (timely && supported)
  let alternative := firstReading || (timely && on silence)
  openCase (rule [left 2100 (put firstReading 600),left 2100 (put alternative 600),fun r => .state (r.get? 0 != r.get? 1),holds (!supported)]) q
def axesP111 : List Row := [[1],[6],[0],[6],[0],[0],[3,6],[4,5,6],[0,1],[0,1]]
def askP111 : Ask := inspectTwo 0 1
def judgeP111 (t : Time) : Row → Gate
  | [notice,proof,silence,agreement] => factsP111 t notice proof silence agreement askP111
  | _ => halt .shape
def P111 : Guard := profile axesP111 judgeP111

end Ledger
