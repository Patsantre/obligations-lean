import Conditions

/-! Условия отдельных дел. Буква t обозначает время и трактовку.
Столбцы задаются уравнениями. Принимается полный набор связанных строк. -/
namespace Ledger
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-- P083. Лимит действует на индивидуализированный остаток. Отдельный тип гарантии сохраняется без вывода о сумме выплаты. -/
def factsP083 (t : Time) (method debt cap : Nat) (q : Ask) : Gate :=
  let connected := debt == 7
  let separate := method == 7
  let scope := put (connected && !separate) cap
  let category := if separate then put connected 3 else bit (scope != 0)
  openCase (rule [left 100 20,tie 0 Term.recorded,mark category,usedUp 0 scope]) q
def axesP083 : List Row := [[1],[20],[0],[20],[0],[0],[1,2,3,4,5,6,7],[7,8],[0,60,100]]
def askP083 : Ask := inspectOne 3
def judgeP083 (t : Time) : Row → Gate
  | [method,debt,cap] => factsP083 t method debt cap askP083
  | _ => halt .shape
def P083 : Guard := profile axesP083 judgeP083

/-- P084. Дефект ипотеки оставляет график основного долга. К залогу относится только созревшая часть в пределах 60. -/
def factsP084 (t : Time) (document required seal : Nat) (q : Ask) : Gate :=
  let validForm := on document && (off required || on seal)
  let matured := 40 + put (live t 10) 60 - 20
  openCase (rule [holds validForm,least (put validForm 60) matured,mark matured,diff 2 1]) q
def axesP084 : List Row := [[1],[5,10],[0],[20],[0],[0],[0,1],[0,1],[0,1]]
def askP084 : Ask := inspectOne 3
def judgeP084 (t : Time) : Row → Gate
  | [document,required,seal] => factsP084 t document required seal askP084
  | _ => halt .shape
def P084 : Guard := profile axesP084 judgeP084

/-- P085. Реституция имеет отдельный срок и своё основание действия условия о санкции. -/
def factsP085 (t : Time) (penalty clause invalid : Nat) (q : Ask) : Gate :=
  let covered := off invalid || off penalty || on clause
  let matured := if on invalid then put (live t 8) 80 else 20
  openCase (rule [left 100 20,mark matured,due covered (1+invalid),usedUp 0 (put covered 60)]) q
def axesP085 : List Row := [[1],[7,8],[0],[20],[0],[0],[0,1],[0,1],[0,1]]
def askP085 : Ask := inspectOne 3
def judgeP085 (t : Time) : Row → Gate
  | [penalty,clause,invalid] => factsP085 t penalty clause invalid askP085
  | _ => halt .shape
def P085 : Guard := profile axesP085 judgeP085

/-- P086. Применимость гарантии к тому же долгу отличается от прекращения акцессорного охвата при нулевом остатке. -/
def factsP086 (t : Time) (repaid bank effective debt : Nat) (q : Ask) : Gate :=
  let linked := on effective && debt == 7
  let accessory := linked && off bank && before repaid 100
  openCase (rule [left 100 repaid,tie 0 Term.recorded,mark (put (linked && on bank) 3 + bit accessory),usedUp 0 (put accessory 100)]) q
def axesP086 : List Row := [[1],[20],[0],[20],[0],[0],[80,99,100],[0,1],[0,1],[7,8]]
def askP086 : Ask := inspectOne 0
def judgeP086 (t : Time) : Row → Gate
  | [repaid,bank,effective,debt] => factsP086 t repaid bank effective debt askP086
  | _ => halt .shape
def P086 : Guard := profile axesP086 judgeP086

/-- P087. Предел охватывает фиксированную и дневную части. Отсечённая величина проверяется по начислению до округления. -/
def factsP087 (t : Time) (base cap : Nat) (q : Ask) : Gate :=
  let fine := 5*10000
  let assessed := fine + base*100
  let bound := cap*10000
  openCase (rule [least bound assessed,balance assessed 0,share (bound-fine) 100]) q
def axesP087 : List Row := [[1],[20],[0],[20],[0],[0],[1499,1500,1501,2000],[4,20,21]]
def askP087 : Ask := inspectOne 0
def judgeP087 (t : Time) : Row → Gate
  | [base,cap] => factsP087 t base cap askP087
  | _ => halt .shape
def P087 : Guard := profile axesP087 judgeP087

/-- P088. Основной долг сохраняется при освобождении от неустойки. Специальный риск учитывается отдельно от вины. -/
def factsP088 (t : Time) (trade innocent force obstacle : Nat) (q : Ask) : Gate :=
  let excuse := on force || on obstacle || (off trade && on innocent)
  openCase (rule [holds (!excuse),triggered 0 (10*t.cut),tie 1 (fun n => .recorded (1000+n))]) q
def axesP088 : List Row := [[1],[2,3],[0],[3],[0],[0],[0,1],[0,1],[0,1],[0,1]]
def askP088 : Ask := inspectOne 1
def judgeP088 (t : Time) : Row → Gate
  | [trade,innocent,force,obstacle] => factsP088 t trade innocent force obstacle askP088
  | _ => halt .shape
def P088 : Guard := profile axesP088 judgeP088

/-- P089. Согласие и отдельная письменная форма оговорки должны охватывать именно четвёртое событие. -/
def factsP089 (t : Time) (clause primary event consent separate : Nat) (q : Ask) : Gate :=
  let binds := clause != 0 && on consent && event == 4
  openCase (rule [holds binds,triggered 0 5,zero]) q
def axesP089 : List Row := [[1],[20],[0],[20],[0],[0],[0,1,2],[0,1],[4,5],[0,1],[0,1]]
def askP089 : Ask := inspectOne 0
def judgeP089 (t : Time) : Row → Gate
  | [clause,primary,event,consent,separate] => factsP089 t clause primary event consent separate askP089
  | _ => halt .shape
def P089 : Guard := profile axesP089 judgeP089

/-- P090. Без разрешения сохраняется законная ставка. При разрешении твёрдый штраф нельзя ранжировать по ставке. Сопоставимая законная ставка является нижней границей. -/
def factsP090 (t : Time) (promised increase lump : Nat) (q : Ask) : Gate :=
  let compareFlat := on increase && on lump
  let higher := before 100 promised && on increase
  let factor := max 100 (put higher promised)
  openCase (rule [mark (if compareFlat then 4 else 2 + bit higher),due (!compareFlat) factor,tie 1 (fun b => .recorded (b*1000))]) q
def axesP090 : List Row := [[1],[20],[0],[20],[0],[0],[50,100,200],[0,1],[0,1]]
def askP090 : Ask := restrict [(0,[4])] (inspectOne 2)
def judgeP090 (t : Time) : Row → Gate
  | [promised,increase,lump] => factsP090 t promised increase lump askP090
  | _ => halt .shape
def P090 : Guard := profile axesP090 judgeP090

/-- P091. Повышение проверяется на том же нарушении и письменном соглашении. Ставка определяет начисление. -/
def factsP091 (t : Time) (consent event written : Nat) (q : Ask) : Gate :=
  let double := on consent && event == 4 && on written
  openCase (rule [mark (2 + bit double),mark (100 + put double 100),tie 1 (fun b => .recorded (b*290))]) q
def axesP091 : List Row := [[1],[20],[0],[20],[0],[0],[0,1],[4,5],[0,1]]
def askP091 : Ask := inspectOne 2
def judgeP091 (t : Time) : Row → Gate
  | [consent,event,written] => factsP091 t consent event written askP091
  | _ => halt .shape
def P091 : Guard := profile axesP091 judgeP091

/-- P092. Одна версия допускает все положительные целые уменьшения. При неделимой исходной единице пробел отделён от реконструкции. -/
def factsP092 (t : Time) (trade requested disproportional rare gain : Nat) (q : Ask) : Gate :=
  let required := if on trade then [disproportional,requested,rare,gain] else [disproportional]
  let permitted := required.all on
  openCase (if permitted then awardOptions t.cut (on t.mode) else rule [zero,mark t.cut,zero]) q
def axesP092 : List Row := [[1],[1,3],[0],[3],[0],[0,1],[0,1],[0,1],[0,1],[0,1],[0,1]]
def askP092 : Ask := restrict [(2,[1])] (inspectOne 1)
def judgeP092 (t : Time) : Row → Gate
  | [trade,requested,disproportional,rare,gain] => factsP092 t trade requested disproportional rare gain askP092
  | _ => halt .shape
def P092 : Guard := wider axesP092 1 (fun x => between 1 x 3) judgeP092

/-- P093. Для увеличенной части проверены обе квалификации. Вопрос о необходимости квалификации может иметь единый ответ. -/
def factsP093 (t : Time) (motion rare profit : Nat) (q : Ask) : Gate :=
  let distinct := on motion && !(on rare && on profit)
  let pending := off t.mode && distinct
  let assessment := fun (statutory : Bool) =>
    let accepted := on motion && (!distinct || statutory)
    rule [holds accepted,holds pending,balance 1 0]
  openCase (if pending then join (assessment true) (assessment false) else assessment (on t.mode)) q
def axesP093 : List Row := [[1],[20],[0],[20],[0],[0,1,2],[0,1],[0,1],[0,1]]
def askP093 : Ask := inspectOne 1
def judgeP093 (t : Time) : Row → Gate
  | [motion,rare,profit] => factsP093 t motion rare profit askP093
  | _ => halt .shape
def P093 : Guard := profile axesP093 judgeP093

/-- P094. Снижение до половины задано для опыта. Перекрытие убытков и зачёт внесённого зависят от вида оговорки. -/
def factsP094 (t : Time) (harm reduction paid separate : Nat) (q : Ask) : Gate :=
  let granted := 30 / (1+reduction)
  let eligible := if on separate then min paid granted else paid
  openCase (rule [mark granted,over harm (put (off separate) granted),total 0 1,pay 2 eligible]) q
def axesP094 : List Row := [[1],[20],[0],[20],[0],[0],[0,10,15,40],[0,1],[0,20,45],[0,1]]
def askP094 : Ask := inspectOne 2
def judgeP094 (t : Time) : Row → Gate
  | [harm,reduction,paid,separate] => factsP094 t harm reduction paid separate askP094
  | _ => halt .shape
def P094 : Guard := profile axesP094 judgeP094

/-- P095. Проверка состава лиц предшествует способу согласования, затем устанавливается определимость предмета. -/
def factsP095 (t : Time) (path surety fixed : Nat) (q : Ask) : Gate :=
  let defects := [(surety != 2,4),(off path,6),(path == 3,1),(off fixed,3)]
  let reason := ((defects.find? Prod.fst).map Prod.snd).getD 0
  openCase (exposure reason 70) q
def axesP095 : List Row := [[1],[20],[0],[20],[0],[0],[0,1,2,3],[0,1,2],[0,1]]
def askP095 : Ask := inspectOne 1
def judgeP095 (t : Time) : Row → Gate
  | [path,surety,fixed] => factsP095 t path surety fixed askP095
  | _ => halt .shape
def P095 : Guard := profile axesP095 judgeP095

/-- P096. При законном основании вместо формы проверяется фактический состав. Для определённого общего объёма добавляется второй долг. -/
def factsP096 (t : Time) (created scope surety : Nat) (q : Ask) : Gate :=
  let defects := [(surety != 2,4),(off created,2),(scope == 2,3)]
  let reason := ((defects.find? Prod.fst).map Prod.snd).getD 0
  openCase (exposure reason (70 + put (on scope) 80)) q
def axesP096 : List Row := [[1],[20],[0],[20],[0],[0],[0,1],[0,1,2],[1,2]]
def askP096 : Ask := inspectOne 1
def judgeP096 (t : Time) : Row → Gate
  | [created,scope,surety] => factsP096 t created scope surety askP096
  | _ => halt .shape
def P096 : Guard := profile axesP096 judgeP096

/-- P097. Общая оговорка не меняет идентификаторов сторон. Лимит 90 применим после проверки связи. -/
def factsP097 (t : Time) (debt debtor creditor blanket : Nat) (q : Ask) : Gate :=
  let matchDebt := on blanket || debt == 7
  let included := off debtor && creditor == 1 && matchDebt
  openCase (rule [holds included,least 70 (put included 90),triggered 0 2]) q
def axesP097 : List Row := [[1],[20],[0],[20],[0],[0],[7,8],[0,3],[1,4],[0,1]]
def askP097 : Ask := inspectOne 1
def judgeP097 (t : Time) : Row → Gate
  | [debt,debtor,creditor,blanket] => factsP097 t debt debtor creditor blanket askP097
  | _ => halt .shape
def P097 : Guard := profile axesP097 judgeP097

end Ledger
