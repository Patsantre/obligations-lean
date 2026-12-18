import Conditions

/-! Условия отдельных дел. Буква t обозначает время и трактовку.
Столбцы задаются уравнениями. Принимается полный набор связанных строк. -/
namespace Ledger
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-- P035. Проверяются все ненулевые указания. Совпадение двух источников означает одно место. -/
def factsP035 (t : Time) (law pact attempt : Nat) (q : Ask) : Gate :=
  let sites := [law,pact].filter (fun x => x != 0)
  let best := sites.headD 21
  let certain := sites.all (· == best)
  openCase (rule [due certain best,holds (certain && attempt == best),holds (!certain)]) q
def axesP035 : List Row := [[1],[20],[0],[20],[0],[0],[0,31],[0,31,32],[21,31,32]]
def askP035 : Ask := restrict [(2,[1])] (inspectOne 0)
def judgeP035 (t : Time) : Row → Gate
  | [law,pact,attempt] => factsP035 t law pact attempt askP035
  | _ => halt .shape
def P035 : Guard := profile axesP035 judgeP035

/-- P036. Специальный адрес либо место объекта. Неудачная попытка оставляет требование повторения. -/
def factsP036 (t : Time) (site stated attempt : Nat) (q : Ask) : Gate :=
  openCase (located site stated attempt) q
def axesP036 : List Row := [[1],[20],[0],[20],[0],[0],[31,32],[0,41],[11,31,41]]
def askP036 : Ask := inspectOne 0
def judgeP036 (t : Time) : Row → Gate
  | [site,stated,attempt] => factsP036 t site stated attempt askP036
  | _ => halt .shape
def P036 : Guard := profile axesP036 judgeP036

/-- P037. Склад используется при отсутствии перевозчика и специального адреса. -/
def factsP037 (t : Time) (carrier stated attempt : Nat) (q : Ask) : Gate :=
  openCase (located (if off carrier then 31 else carrier) stated attempt) q
def axesP037 : List Row := [[1],[20],[0],[20],[0],[0],[0,32,33],[0,31],[31,32]]
def askP037 : Ask := inspectOne 0
def judgeP037 (t : Time) : Row → Gate
  | [carrier,stated,attempt] => factsP037 t carrier stated attempt askP037
  | _ => halt .shape
def P037 : Guard := profile axesP037 judgeP037

/-- P038. Осведомлённость при возникновении и профессиональная деятельность нужны вместе при отсутствии другого адреса. -/
def factsP038 (t : Time) (business known stated attempt : Nat) (q : Ask) : Gate :=
  openCase (located (11 + put (on business && on known) 20) stated attempt) q
def axesP038 : List Row := [[1],[20],[0],[20],[0],[0],[0,1],[0,1],[0,41],[11,31]]
def askP038 : Ask := inspectOne 0
def judgeP038 (t : Time) : Row → Gate
  | [business,known,stated,attempt] => factsP038 t business known stated attempt askP038
  | _ => halt .shape
def P038 : Guard := profile axesP038 judgeP038

/-- P039. Кредитор привязывает наличное исполнение, адрес плательщика не входит в привязку. -/
def factsP039 (t : Time) (payer payee stated attempt : Nat) (q : Ask) : Gate :=
  openCase (located payee stated attempt) q
def axesP039 : List Row := [[1],[20],[0],[20],[0],[0],[11,12],[21,22],[0,11],[11,21]]
def askP039 : Ask := inspectOne 0
def judgeP039 (t : Time) : Row → Gate
  | [payer,payee,stated,attempt] => factsP039 t payer payee stated attempt askP039
  | _ => halt .shape
def P039 : Guard := profile axesP039 judgeP039

/-- P040. Для перевода определяющий адрес относится к банку нужного счёта. -/
def factsP040 (t : Time) (office stated attempt : Nat) (q : Ask) : Gate :=
  openCase (located office stated attempt) q
def axesP040 : List Row := [[1],[20],[0],[20],[0],[0],[33,34],[0,21],[21,33]]
def askP040 : Ask := inspectOne 0
def judgeP040 (t : Time) : Row → Gate
  | [office,stated,attempt] => factsP040 t office stated attempt askP040
  | _ => halt .shape
def P040 : Guard := profile axesP040 judgeP040

/-- P041. При отсутствии специального вида действует привязка к должнику. -/
def factsP041 (t : Time) (payer payee stated attempt : Nat) (q : Ask) : Gate :=
  openCase (located payer stated attempt) q
def axesP041 : List Row := [[1],[20],[0],[20],[0],[0],[11,12],[21,22],[0,21],[11,21]]
def askP041 : Ask := inspectOne 0
def judgeP041 (t : Time) : Row → Gate
  | [payer,payee,stated,attempt] => factsP041 t payer payee stated attempt askP041
  | _ => halt .shape
def P041 : Guard := profile axesP041 judgeP041

/-- P042. Момент смены адреса установлен. Расход и риск относятся к одному участнику. -/
def factsP042 (t : Time) (mover msg : Nat) (q : Ask) : Gate :=
  let moved := live t 8
  let cost := put moved 9
  openCase (rule [mark (11+put moved 20),due (mover == 10) cost,balance cost 1,due moved mover,tie 3 Term.recorded]) q
def axesP042 : List Row := [[1],[7,8,10],[0],[20],[0],[0],[10,20],[7,9]]
def askP042 : Ask := inspectTwo 3 4
def judgeP042 (t : Time) : Row → Gate
  | [mover,msg] => factsP042 t mover msg askP042
  | _ => halt .shape
def P042 : Guard := profile axesP042 judgeP042

/-- P043. Рублёвый долг сохраняется до полной уплаты. Стороны определяются только при наличии остатка. -/
def factsP043 (t : Time) (paid externalRate : Nat) (q : Ask) : Gate :=
  openCase (tenderCurrency (bit (before paid 100)) 1 (100-paid)) q
def axesP043 : List Row := [[1],[8,9],[0],[20],[0],[0],[0,30,100],[0,1]]
def askP043 : Ask := restrict [(0,[2,3])] (inspectOne 2)
def judgeP043 (t : Time) : Row → Gate
  | [paid,externalRate] => factsP043 t paid externalRate askP043
  | _ => halt .shape
def P043 : Guard := profile axesP043 judgeP043

/-- P044. Проверяется наличие нужной котировки. Множитель той же строки задаёт рублёвую сумму. -/
def factsP044 (t : Time) (day published fixed privateSource : Nat) (q : Ask) : Gate :=
  let dated := if on fixed then 8 else day
  let available := on published || on privateSource
  let rate := if on privateSource then 4 else dated-6
  openCase (rule [holds available,due available rate,tie 1 (fun x => .recorded (x*30)),balance 1 0]) q
def axesP044 : List Row := [[1],[20],[0],[20],[0],[0],[8,9],[0,1],[0,1],[0,1]]
def askP044 : Ask := restrict [(3,[1])] (inspectOne 2)
def judgeP044 (t : Time) : Row → Gate
  | [day,published,fixed,privateSource] => factsP044 t day published fixed privateSource askP044
  | _ => halt .shape
def P044 : Guard := profile axesP044 judgeP044

/-- P045. Валютная оговорка. Запасной рублёвый путь при недействительности моделируется только в режиме 1. -/
def factsP045 (t : Time) (permission unpaid : Nat) (q : Ask) : Gate :=
  let convert := permission == 2 && on t.mode
  let status := if off unpaid then 0 else if convert || on permission then 1 else if off permission then 2 else 3
  openCase (tenderCurrency status (if convert then 1 else 2) (unpaid + put convert unpaid)) q
def axesP045 : List Row := [[1],[8],[0],[8],[0],[0,1],[0,1,2],[0,30]]
def askP045 : Ask := restrict [(0,[2,3]),(0,[0])] (inspectOne 1)
def judgeP045 (t : Time) : Row → Gate
  | [permission,unpaid] => factsP045 t permission unpaid askP045
  | _ => halt .shape
def P045 : Guard := profile axesP045 judgeP045

/-- P046. Сумма за пользование проверяется интервалом округления до единицы. Согласованный ноль имеет своё основание. -/
def factsP046 (t : Time) (business exclusion refinance agreed : Nat) (q : Ask) : Gate :=
  let accrues := on business && off exclusion
  let rate := if off agreed then refinance else agreed
  let basis := put (accrues && rate > 1) (2100 * rate)
  let scale := 365 * 10000
  openCase (rule [holds (!accrues || rate != 0),share (basis + scale/2) scale,tie 1 (fun x => .state (x == 20))]) q
def axesP046 : List Row := [[1],[1],[0],[1],[0],[0],[0,1],[0,1],[0,33892,33893,35000,35630,35631],[0,1,35000]]
def askP046 : Ask := restrict [(0,[0])] (inspectOne 1)
def judgeP046 (t : Time) : Row → Gate
  | [business,exclusion,refinance,agreed] => factsP046 t business exclusion refinance agreed askP046
  | _ => halt .shape
def P046 : Guard := profile axesP046 judgeP046

/-- P047. При ничтожной оговорке база исходная независимо от заявки. У разрешённой оговорки предел задают проценты за пользование. -/
def factsP047 (t : Time) (category requested delay : Nat) (q : Ask) : Gate :=
  let possible := off category || atMost requested 20
  let included := possible && category != 0
  openCase (rule [holds possible,due possible (100 + put included requested),pay 1 100]) q
def axesP047 : List Row := [[1],[20],[0],[20],[0],[0],[0,1,2],[0,10,20,21],[0,9]]
def askP047 : Ask := restrict [(0,[0])] (inspectOne 2)
def judgeP047 (t : Time) : Row → Gate
  | [category,requested,delay] => factsP047 t category requested delay askP047
  | _ => halt .shape
def P047 : Guard := profile axesP047 judgeP047

/-- P048. Платёж направляется ко второму периоду либо сперва к первому. Издержки предшествуют второму основному долгу. -/
def factsP048 (t : Time) (growth directed paid cost : Nat) (q : Ask) : Gate :=
  let pot := put (live t 12) paid
  let second := 100 + put (on growth) 10
  let firstPart := min 100 (put (off directed) pot)
  let rest := pot - firstPart
  openCase (rule [left 100 firstPart,left second (rest-cost),balance 100 0,least (second+cost) rest,sumLeft pot 2 3]) q
def axesP048 : List Row := [[1],[11,12,13],[0],[20],[0],[0],[0,1],[0,1],[100,220],[0,10]]
def askP048 : Ask := inspectOne 4
def judgeP048 (t : Time) : Row → Gate
  | [growth,directed,paid,cost] => factsP048 t growth directed paid cost askP048
  | _ => halt .shape
def P048 : Guard := wider axesP048 8 (fun _ => true) judgeP048

end Ledger
