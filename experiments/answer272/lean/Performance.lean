import Conditions

/-! Условия отдельных дел. Буква t обозначает время и трактовку.
Столбцы задаются уравнениями. Принимается полный набор связанных строк. -/
namespace Ledger
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-- P067. Отсрочка оценивается на день каждого письма. Повторное вручение имеет самостоятельную дату. -/
def factsP067 (t : Time) (firstStay secondStay extraLetter : Nat) (q : Ask) : Gate :=
  let a := (off firstStay && live t 5) || (on extraLetter && live t 12)
  let b := off secondStay && live t 10
  openCase (rule [holds (!(a || b)),holds (!b),holds (!a),holds (a && b)]) q
def axesP067 : List Row := [[1],[9,10,11,12],[0],[20],[0],[0],[0,1],[0,1],[0,1]]
def askP067 : Ask := inspectOne 2
def judgeP067 (t : Time) : Row → Gate
  | [firstStay,secondStay,extraLetter] => factsP067 t firstStay secondStay extraLetter askP067
  | _ => halt .shape
def P067 : Guard := profile axesP067 judgeP067

/-- P068. Остаток один у двух кредиторов. Письмо меняет адресата, полученный излишек не засчитывается. -/
def factsP068 (t : Time) (recipient cash direction : Nat) (q : Ask) : Gate :=
  let proper := off direction || recipient == 21
  let ceiling := 100-40
  openCase (rule [least cash (put proper ceiling),balance ceiling 0,tie 1 Term.recorded,balance cash 0,holds proper]) q
def axesP068 : List Row := [[1],[10],[0],[10],[0],[0],[20,21],[59,60,70],[0,1]]
def askP068 : Ask := inspectOne 3
def judgeP068 (t : Time) : Row → Gate
  | [recipient,cash,direction] => factsP068 t recipient cash direction askP068
  | _ => halt .shape
def P068 : Guard := profile axesP068 judgeP068

/-- P069. После погашения внешнего долга внутренние перечисления связаны с конкретными адресатами. -/
def factsP069 (t : Time) (extraA toThird : Nat) (q : Ask) : Gate :=
  let toFirst := 10 + extraA
  let beyond := (toFirst-30) + (toThird-20)
  openCase (rule [left 30 toFirst,zero,left 20 toThird,total 0 2,mark beyond]) q
def axesP069 : List Row := [[1],[20],[0],[20],[0],[0],[0,19,20,25],[0,20,21]]
def askP069 : Ask := inspectOne 3
def judgeP069 (t : Time) : Row → Gate
  | [extraA,toThird] => factsP069 t extraA toThird askP069
  | _ => halt .shape
def P069 : Guard := profile axesP069 judgeP069

/-- P070. Разрешённый предмет, компетентный орган и препятствие требуются вместе. -/
def factsP070 (t : Time) (object court obstacle : Nat) (q : Ask) : Gate :=
  openCase (lodge (between 1 object 2 && before court 2 && on obstacle)) q
def axesP070 : List Row := [[1],[10],[0],[10],[0],[0],[1,2,3],[0,1,2],[0,1]]
def askP070 : Ask := inspectOne 1
def judgeP070 (t : Time) : Row → Gate
  | [object,court,obstacle] => factsP070 t object court obstacle askP070
  | _ => halt .shape
def P070 : Guard := profile axesP070 judgeP070

/-- P071. Для основания отсутствия проверяются оба возможных получателя в надлежащем месте. -/
def factsP071 (t : Time) (obstacle creditor agent : Nat) (q : Ask) : Gate :=
  openCase (lodge (on obstacle && [creditor,agent].all off)) q
def axesP071 : List Row := [[1],[10],[0],[10],[0],[0],[0,1],[0,1],[0,1]]
def askP071 : Ask := inspectOne 0
def judgeP071 (t : Time) : Row → Gate
  | [obstacle,creditor,agent] => factsP071 t obstacle creditor agent askP071
  | _ => halt .shape
def P071 : Guard := profile axesP071 judgeP071

/-- P072. Юридическая неспособность получить сама по себе не исключает передачу через представителя. -/
def factsP072 (t : Time) (obstacle unable proxy : Nat) (q : Ask) : Gate :=
  openCase (lodge (on obstacle && on unable && off proxy)) q
def axesP072 : List Row := [[1],[10],[0],[10],[0],[0],[0,1],[0,1],[0,1]]
def askP072 : Ask := inspectOne 0
def judgeP072 (t : Time) : Row → Gate
  | [obstacle,unable,proxy] => factsP072 t obstacle unable proxy askP072
  | _ => halt .shape
def P072 : Guard := profile axesP072 judgeP072

/-- P073. Кандидатуры различны и неопределённость очевидна. Повтор того же имени исключён. -/
def factsP073 (t : Time) (obstacle rival obvious : Nat) (q : Ask) : Gate :=
  openCase (lodge (on obstacle && rival != 20 && on obvious)) q
def axesP073 : List Row := [[1],[10],[0],[10],[0],[0],[0,1],[20,21],[0,1]]
def askP073 : Ask := inspectOne 0
def judgeP073 (t : Time) : Row → Gate
  | [obstacle,rival,obvious] => factsP073 t obstacle rival obvious askP073
  | _ => halt .shape
def P073 : Guard := profile axesP073 judgeP073

/-- P074. Самостоятельные основания при совпадении дают право на однократное внесение. -/
def factsP074 (t : Time) (obstacle evade late : Nat) (q : Ask) : Gate :=
  openCase (lodge (on obstacle && (on evade || on late))) q
def axesP074 : List Row := [[1],[10],[0],[10],[0],[0],[0,1],[0,1],[0,1]]
def askP074 : Ask := inspectOne 0
def judgeP074 (t : Time) : Row → Gate
  | [obstacle,evade,late] => factsP074 t obstacle evade late askP074
  | _ => halt .shape
def P074 : Guard := profile axesP074 judgeP074

/-- P075. В договорной ветви зафиксирована редакция правила о нотариусе и допустимом предмете. -/
def factsP075 (t : Time) (object venue pact : Nat) (q : Ask) : Gate :=
  openCase (lodge (off t.mode && on pact && off venue && between 1 object 2)) q
def axesP075 : List Row := [[1],[10],[0],[10],[0],[0,1],[1,2,3],[0,1],[0,1]]
def askP075 : Ask := inspectOne 0
def judgeP075 (t : Time) : Row → Gate
  | [object,venue,pact] => factsP075 t object venue pact askP075
  | _ => halt .shape
def P075 : Guard := profile axesP075 judgeP075

/-- P076. Судебный депозит с дня 5, уведомление в день 6 и выдача в день 8. Вариант о доходе меняет назначение дохода. -/
def factsP076 (t : Time) (path notice : Nat) (q : Ask) : Gate :=
  let issued := live t 8
  let refund := issued && off path
  let income := issued && (refund || off t.mode)
  let who := if on path then 20 else 10
  openCase (rule [left 100 (put refund 100),holds (on notice && live t 6),due income who,due income 7,due issued 100]) q
def axesP076 : List Row := [[1],[5,7,8],[0],[20],[0],[0,1],[0,1],[0,1]]
def askP076 : Ask := inspectOne 0
def judgeP076 (t : Time) : Row → Gate
  | [path,notice] => factsP076 t path notice askP076
  | _ => halt .shape
def P076 : Guard := profile axesP076 judgeP076

/-- P077. Лишь состоявшийся возврат снимает зачёт внесения. Прощение устраняет взыскание цены отдельно от условия оплаты. -/
def factsP077 (t : Time) (path waiver : Nat) (q : Ask) : Gate :=
  let returned := off path && live t 8
  let balanceDue := returned && off waiver
  openCase (rule [due (!returned) 100,due balanceDue 100,holds (!returned),due balanceDue 20]) q
def axesP077 : List Row := [[1],[7,8,9],[0],[20],[0],[0],[0,1],[0,1]]
def askP077 : Ask := inspectOne 1
def judgeP077 (t : Time) : Row → Gate
  | [path,waiver] => factsP077 t path waiver askP077
  | _ => halt .shape
def P077 : Guard := profile axesP077 judgeP077

/-- P078. Полный документ при конфликте отметок остановлен. Для U отдельно проверены варианты события и его отсутствия. -/
def factsP078 (t : Time) (received event certificate : Nat) (q : Ask) : Gate :=
  let narrow := noticeView received t.cut event certificate
  let pending := off event && off certificate
  let effect := on certificate && between 15 received (t.cut-2)
  let detail := rule [holds pending,holds effect,triggered 1 (received+2)]
  if on event && on certificate then .stop .evidence narrow else openCase detail (fun _ => narrow)
def axesP078 : List Row := [[1],[22,23],[0],[25],[0],[0],[0,14,15,21],[0,1],[0,1]]
def askP078 : Ask := inspectOne 1
def judgeP078 (t : Time) : Row → Gate
  | [received,event,certificate] => factsP078 t received event certificate askP078
  | _ => halt .shape
def P078 : Guard := profile axesP078 judgeP078

/-- P079. Для предоплаты оценивается всё требование. Недостача считается независимо от специального разрешения. -/
def factsP079 (t : Time) (units overrideLaw : Nat) (q : Ask) : Gate :=
  let enforce := on overrideLaw || units == 4
  openCase (rule [holds enforce,triggered 0 40,left 4 units]) q
def axesP079 : List Row := [[1],[2],[0],[2],[0],[0],[0,3,4],[0,1]]
def askP079 : Ask := inspectOne 1
def judgeP079 (t : Time) : Row → Gate
  | [units,overrideLaw] => factsP079 t units overrideLaw askP079
  | _ => halt .shape
def P079 : Guard := profile axesP079 judgeP079

/-- P080. Защищаемый размер ограничен остатком цены и стоимостью недопоставки. -/
def factsP080 (t : Time) (units paid : Nat) (q : Ask) : Gate :=
  let deficit := (4-units)*10
  openCase (rule [left 40 paid,least (40-paid) deficit,diff 0 1,mark deficit]) q
def axesP080 : List Row := [[1],[2],[0],[2],[0],[0],[0,2,3,4],[10,25,40]]
def askP080 : Ask := inspectOne 2
def judgeP080 (t : Time) : Row → Gate
  | [units,paid] => factsP080 t units paid askP080
  | _ => halt .shape
def P080 : Guard := wider axesP080 6 (fun x => between 0 x 4) judgeP080

/-- P081. Сначала проверяются остаток и заявление. Вклад встречной стороны оценивается после этих ограничений. -/
def factsP081 (t : Time) (goods paid request declaration : Nat) (q : Ask) : Gate :=
  let balanceN := 40-paid
  let limit := balanceN - put (on declaration) 10
  let excess := !between 1 request balanceN
  let held := before limit request
  let missing := before (goods*10) (paid+request)
  let reason := if excess then 2 else if held then 4 else if missing then 3 else 1
  openCase (rule [mark reason,zero,holds (reason == 1),due (!excess) (if held then limit else put (!missing) request)]) q
def axesP081 : List Row := [[1],[2],[0],[2],[0],[0],[2,3],[10,11],[0,10,11,21,31],[0,1]]
def askP081 : Ask := inspectOne 0
def judgeP081 (t : Time) : Row → Gate
  | [goods,paid,request,declaration] => factsP081 t goods paid request declaration askP081
  | _ => halt .shape
def P081 : Guard := profile axesP081 judgeP081

/-- P082. Отсутствующие вещи устанавливаются на дату. Расчёт удержания зависит от выбранного варианта условия. -/
def factsP082 (t : Time) (policy goods cure : Nat) (q : Ask) : Gate :=
  let units := put (!(on cure && live t 3)) (4-goods)
  let cap := if policy == 1 then 40 else if policy == 2 then 5 else put (off policy) (10*units)
  openCase (rule [due (live t 2 && units != 0) cap,balance 40 0,mark units]) q
def axesP082 : List Row := [[1],[1,2,3],[0],[3],[0],[0],[0,1,2,3],[2,4],[0,1]]
def askP082 : Ask := inspectOne 0
def judgeP082 (t : Time) : Row → Gate
  | [policy,goods,cure] => factsP082 t policy goods cure askP082
  | _ => halt .shape
def P082 : Guard := profile axesP082 judgeP082

end Ledger
