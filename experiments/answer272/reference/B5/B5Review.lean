import B5Bounds
import B5Orders
namespace B5
open Obligations Obligations.Audit Obligations.Audit.Trial272 SubjectB.Dockets

/-- Изменение с 14.2 в журнале, конструкция для вопроса об известном
к моменту (k,h) содержимом. Более позднее согласие принципала в 15.2. -/
def limits (c k h retro : Nat) : Record :=
  let external := 14 ≤ c && (14 < k || (14 == k && 2 ≤ h))
  let signed := 15 < k || (15 == k && 2 ≤ h)
  let internal := external && signed && (retro == 1 || 15 ≤ c)
  [if external then 600 else 400,if internal then 600 else 400,
   if external && !internal then 100 else 0]

def authority (support found span c : Nat) : Record :=
  let yes := support == 1 && found ≤ 33 && span ≤ 7
  let no := support == 0 || 33 < found
  if c < 41 then
    if no then [0,1,0] else if yes then [1,2,17] else [2,4,0]
  else [0,if yes then 5 else 1,0]

def release (c act obj : Nat) : Record :=
  let arrived := (act == 1 && 14 ≤ c) || (act == 2 && 14 < c)
  let returned := 15 ≤ c && (obj == 2 || obj == 3)
  let prior := arrived && returned
  let endReason := if prior then act else if 20 < c then 3 else 0
  [bit (endReason == 0), bit returned, bit (arrived && !returned), endReason]

def repay (c event cash : Nat) : Record :=
  let used := if c ≥ 3 && event == 5 then 8 else 0
  let closed := c ≥ 4 || used == 8
  let back := if c ≥ 5 then cash else 0
  let locked := if closed then 0 else 10
  [locked,10-used-locked-back,back,used,bit closed]

def accrual (c clause cash : Nat) : Record :=
  let amount := if clause == 1 then c-1 else 0
  let paid := if c ≥ 2 then cash else 0
  [amount,paid,amount-paid,paid-amount]

/-- Альтернативные уточнения. При неопределённости договора об отмене
запрета снова вызываем PublicAct через исходный адаптер. -/
def fillTerms (p : Trial) (v : Vector) (which : Input → Outcomes) : Outcomes :=
  match v with
  | [a,c,t,k,u,m,wrong,_,lift] =>
    [0,1].bind fun x => which (input p.key [a,c,t,k,u,m,wrong,x,lift])
  | _ => []

def insurerShare (excluded intent same link cash known : Nat) : Record :=
  if same == 0 || (excluded == 1 && intent == 0) then [0,0,80,20]
  else if known < 6 then [2,0,0,20]
  else if link != 1 then [0,0,80,20]
  else [1,min 80 cash,80-cash,20]

def outlay (grounds who cause cost : Nat) : Record :=
  let applies := who == 1 || who == 3
  if !applies || cause == 0 || grounds == 1 then [0,0,0]
  else if grounds == 2 then [3,0,0] else if cause == 2 then [2,0,0]
  else [1,who,cost]

def title (harm judged yes : Nat) : Record :=
  let violation := yes == 0
  let disputed := violation && harm == 1
  if disputed && judged == 1 then [1,6,3,0]
  else [bit violation, if disputed then 5 else 1, 6,100]

def adjudication (issue intent ruling seen : Nat) : Record :=
  let reviewed := issue == 1 && 20 ≤ seen && ruling > 0
  let defect := reviewed && ruling < 80000 && intent == 0
  let awaitAct := issue == 1 && intent == 1 && !reviewed
  let amount := if reviewed then ruling else 80000
  if defect || awaitAct then [80000,0,0,1] else [80000,amount,amount-25000,0]

def recheck (p : Trial) (v fs : Vector) : Outcomes :=
  p.independent (input p.key (v.take 6 ++ fs))

/-- Профиль 3 означает, что окончательная квалификация ещё неизвестна.
Пустой ответ не выбрасывается при проверке совпадения. -/
def qualifications (p : Trial) (v : Vector) (d k : Nat) : Outcomes :=
  match ([0,1,2].map (fun who => recheck p v [who,d,k])).eraseDups with
  | [rs] => rs
  | _ => [[0,0,0,0,0]]

/-- Вторая реализация меняется только в указанной части постановки.
В частности, мотив отказа в P140 остаётся несогласованным. -/
def compareBill (n : Nat) (p : Trial) (v : Vector) (b : Outcomes) : Outcomes :=
  let c := v.getD 1 0
  let k := v.getD 3 0
  match n, v.drop 6 with
  | 130, [r,t] => [limits c k t r]
  | 139, [a,l,i] => bySearch a l i
  | 141, [s,h,d] => [authority s h d c]
  | 143, [g,w,q,x] => [outlay g w q x]
  | 144, [x,l] => if 0 < x && c == 41 && l == 5 then predicted x c l else [schedule c x l 0]
  | 148, [a,x] => [release c a x]
  | 156, [2,_] => [[2,0,0,0,0]]
  | 157, [g,x,a] => agreement g x a (v.getD 5 0)
  | 159, [event,cash] => [repay c event cash]
  | 161, [enabled,cash] => [accrual c enabled cash]
  | 175, [e,i,s,l,x] => [insurerShare e i s l x k]
  | 178, [3,d,knows] => qualifications p v d knows
  | 179, [_,h,j,y] => [title h j y]
  | 203, [0,_] => recheck p v [0,0]
  | 247, [q,i,u] => [adjudication q i u k]
  | 269, [0,2,1] => if 15 ≤ c then fillTerms p v p.independent else b
  | _, _ => b

def applied (n : Nat) (p : Trial) (v : Vector) (a : Outcomes) : Outcomes :=
  let c := v.getD 1 0
  match n, v.drop 6 with
  | 144, [x,5] => if 0 < x && c == 41 then withOrders x c 5 else a
  | 269, [0,2,1] => if 15 ≤ c then fillTerms p v p.applyRules else a
  | _, _ => a

def bookCheck (n : Nat) (p : Trial) (v : Vector) (r : Record) : Bool :=
  let c := v.getD 1 0
  match n, v.drop 6, r with
  | 144, [x,t], [route,now,hold] =>
    if t < 5 then route == 3 && now + hold == 0
    else
      let paid := if 41 < c then x else 0
      now*hold == 0 && (min paid 17 + now + hold == 17 ||
        (c == 41 && min x 17 + now + hold == 17)) &&
      (c < 41 || hold == 0)
  | 159, [_,x], [hold,due,back,used,closed] =>
    hold+due+back+used == 10 && hold*closed == 0 && back == (if 5 ≤ c then x else 0)
  | _, _, _ => p.invariant (input p.key v) r

end B5
