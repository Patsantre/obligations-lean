import Conditions

/-! Условия отдельных дел. Буква t обозначает время и трактовку.
Столбцы задаются уравнениями. Принимается полный набор связанных строк. -/
namespace Ledger
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-- P015. Сначала проверяются все действующие условия количества. Обычай восполняет молчание обоих источников. -/
def factsP015 (t : Time) (pact statute qty loc : Nat) (q : Ask) : Gate :=
  let conditions := (off pact || qty == 10) && (off statute || qty == 12)
  let quantity := conditions && (on pact || on statute || qty == 8)
  openCase (rule [holds (quantity && loc == 7),holds (!quantity),holds (loc != 7),holds (on pact && on statute)]) q
def axesP015 : List Row := [[1],[20],[0],[20],[0],[0],[0,1],[0,1],[8,10,12],[7,9]]
def askP015 : Ask := inspectOne 3
def judgeP015 (t : Time) : Row → Gate
  | [pact,statute,qty,loc] => factsP015 t pact statute qty loc askP015
  | _ => halt .shape
def P015 : Guard := profile axesP015 judgeP015

/-- P016. Обе уступки младшим уменьшают один долг. При дефиците контроль распределения останавливается на размере нехватки. -/
def factsP016 (t : Time) (face notice : Nat) (q : Ask) : Gate :=
  let promised := 15 + 10
  let sent := 8 + 3
  let funded := atMost promised face
  openCase (rule [holds funded,over promised face,left (put funded face) sent,left (put funded promised) sent]) q
def axesP016 : List Row := [[1],[20],[0],[20],[0],[0],[15,24,25,26],[0,1]]
def askP016 : Ask := inspectOne 1
def judgeP016 (t : Time) : Row → Gate
  | [face,notice] => factsP016 t face notice askP016
  | _ => halt .shape
def P016 : Guard := profile axesP016 judgeP016

/-- P017. Переводы младших перераспределяют долг. Общий остаток проверяется по двум платежам заёмщика. -/
def factsP017 (t : Time) (paid sent : Nat) (q : Ask) : Gate :=
  let forwarded := sent + 3
  let net := 30+50+40 - (paid+16)
  openCase (rule [left 30 forwarded,balance net 0,left (15+10) forwarded,total 0 1]) q
def axesP017 : List Row := [[1],[20],[0],[20],[0],[0],[15,20,21,50],[0,8,15]]
def askP017 : Ask := inspectOne 2
def judgeP017 (t : Time) : Row → Gate
  | [paid,sent] => factsP017 t paid sent askP017
  | _ => halt .shape
def P017 : Guard := profile axesP017 judgeP017

/-- P018. Сторонами соглашения являются три банка. Извещение заёмщика не делает его стороной. -/
def factsP018 (t : Time) (who info intentional : Nat) (q : Ask) : Gate :=
  let bank := [20,30,40].contains who
  openCase (rule [holds bank,holds (bank && on intentional),holds ([20,30,40].contains 10)]) q
def axesP018 : List Row := [[1],[20],[0],[20],[0],[0],[10,20,30,40,50],[0,1],[0,1]]
def askP018 : Ask := inspectOne 2
def judgeP018 (t : Time) : Row → Gate
  | [who,info,intentional] => factsP018 t who info intentional askP018
  | _ => halt .shape
def P018 : Guard := profile axesP018 judgeP018

/-- P019. При коллизии учитываются обе версии силы закона. Продавец и покупатель вместе несут расход ровно один раз. -/
def factsP019 (t : Time) (statute clause force fee : Nat) (q : Ask) : Gate :=
  let clash := on statute && on clause
  let resolve := fun (mandatory : Bool) =>
    let buyer := on clause && !(on statute && mandatory)
    rule [holds (!clash),unit,mark (10 + put buyer 10),due (!buyer) fee,balance fee 3]
  openCase (refineFact force resolve) q
def axesP019 : List Row := [[1],[20],[0],[20],[0],[0],[0,1],[0,1],[0,1,2],[0,12,19]]
def askP019 : Ask := inspectOne 2
def judgeP019 (t : Time) : Row → Gate
  | [statute,clause,force,fee] => factsP019 t statute clause force fee askP019
  | _ => halt .shape
def P019 : Guard := wider axesP019 9 (fun _ => true) judgeP019

/-- P020. Приоритет прямого основания над оговоркой сохраняется и без вручения. Срок ожидания два дня. -/
def factsP020 (t : Time) (source pact served : Nat) (q : Ask) : Gate :=
  let ground := if off source then put (on pact) 3 else source
  let clock := on served && ground != 0
  openCase (rule [mark ground,due clock (5+2),holds (clock && live t (5+2))]) q
def axesP020 : List Row := [[1],[6,7],[0],[20],[0],[0],[0,1,2],[0,1],[0,1]]
def askP020 : Ask := inspectOne 2
def judgeP020 (t : Time) : Row → Gate
  | [source,pact,served] => factsP020 t source pact served askP020
  | _ => halt .shape
def P020 : Guard := profile axesP020 judgeP020

/-- P021. Разрешение относится к оговорке. Для двух непредпринимателей при отсутствии разрешения оставлены оба прочтения. -/
def factsP021 (t : Time) (business counter permit pact : Nat) (q : Ask) : Gate :=
  let entitled := if on permit || on counter then 1 else if on business then 0 else 2
  let activate := fun (right : Bool) =>
    let delivered := right && on pact
    rule [due delivered 3,due delivered (5+2),holds (delivered && live t 7)]
  openCase (refineFact entitled activate) q
def axesP021 : List Row := [[1],[20],[0],[20],[0],[0],[0,1],[0,1],[0,1],[0,1]]
def askP021 : Ask := inspectOne 2
def judgeP021 (t : Time) : Row → Gate
  | [business,counter,permit,pact] => factsP021 t business counter permit pact askP021
  | _ => halt .shape
def P021 : Guard := profile axesP021 judgeP021

/-- P022. Сумма возникает после ожидания. Освобождение при нарушении выделено в иной режим. В основном чтении сохраняется пробел. -/
def factsP022 (t : Time) (receipt wait paid breach : Nat) (q : Ask) : Gate :=
  let effective := live t (receipt+wait)
  let fee := put (effective && off breach) 30
  let gap := effective && on breach && off t.mode
  openCase (rule [mark fee,least fee paid,diff 0 1,balance (put (!gap) paid) 1,holds gap]) q
def axesP022 : List Row := [[1],[7,8,9],[0],[20],[0],[0,1],[5,6],[3,4],[10,37],[0,1]]
def askP022 : Ask := restrict [(4,[1])] (inspectOne 2)
def judgeP022 (t : Time) : Row → Gate
  | [receipt,wait,paid,breach] => factsP022 t receipt wait paid breach askP022
  | _ => halt .shape
def P022 : Guard := profile axesP022 judgeP022

/-- P023. При неделимости, одновременности и полной передаче правило о частях неприменимо. -/
def factsP023 (t : Time) (divisible together amount permit : Nat) (q : Ask) : Gate :=
  let inside := on divisible && off together && between 1 amount 99
  let judgment := put inside (1+permit)
  let check := rule [mark judgment,tie 0 Term.recorded,unit,due (inside && on permit) amount]
  openCase check (if inside then q else fun _ => .inapplicable) (inside && off permit)
def axesP023 : List Row := [[1],[20],[0],[20],[0],[0],[0,1],[0,1],[40,100],[0,1]]
def askP023 : Ask := restrict [(1,[0])] (inspectOne 3)
def judgeP023 (t : Time) : Row → Gate
  | [divisible,together,amount,permit] => factsP023 t divisible together amount permit askP023
  | _ => halt .shape
def P023 : Guard := profile axesP023 judgeP023

/-- P024. Считаются только фактические поступления либо первоначальная передача, повторное зачисление исключено. -/
def factsP024 (t : Time) (recipient authority : Nat) (q : Ask) : Gate :=
  let remitted := put (live t 6) 30 + put (live t 8) 70
  let version := fun (authorized : Bool) =>
    let credit := if recipient == 20 || authorized then put (live t 4) 100 else remitted
    rule [least credit 100,balance 100 0,mark 60,tie 1 (fun x => .state (off x))]
  openCase (refineFact authority version) q
def axesP024 : List Row := [[1],[3,4,5,7,8],[0],[20],[0],[0],[20,30],[0,1,2]]
def askP024 : Ask := inspectOne 1
def judgeP024 (t : Time) : Row → Gate
  | [recipient,authority] => factsP024 t recipient authority askP024
  | _ => halt .shape
def P024 : Guard := profile axesP024 judgeP024

end Ledger
