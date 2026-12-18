import Audit.Trial272.Kernel
import Audit.BookAssignedTests
import Audit.BookOffsetTests
import Audit.BookPointClaimsTitle
import Audit.CessionFull

namespace Obligations.Audit.Trial272.Transfer
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

set_option maxHeartbeats 80000000
open AssignedSetoff (Reading)
def readAs (m : Nat) : Reading :=
  match m with
  | 0 => .sarbash2016
  | 1 => .inclusive322
  | _ => .plenum54

def writer (sender : Nat) : Cession.Sender :=
  if sender == 20 then .old else if sender == 30 then .new else .other

def recordBill (a : Cession.Input) (p : Cession.Raw) : Record :=
  let z := Cession.totals a p
  let posted := p.2.ledger
  let pLeft := (posted.remaining p.2.notice.passive.target a.cut).toOption.getD 999
  let aLeft := (posted.remaining p.2.notice.active.target a.cut).toOption.getD 999
  [bit z.compliant,z.transferred,z.applied,z.old,z.new,aLeft,pLeft,posted.entries.length,
    posted.book.records.length]

def billInput (opens who msg cap part pre law special limit consent mode : Nat) : Cession.Input :=
  Cession.atCut {arisen := opens, sender := writer who, receipt := some (on msg), cap := cap, share := part, paid := pre, lawBan := on law, specialConsent := on special, covenant := on limit, consent := on consent} (readAs mode)

def runBill (a : Cession.Input) (ground mat : Nat) :=
  let g := {Cession.basis a with arisen := atDay ground}
  let change := fun (n : Setoff.Notice Nat) =>
    if mat == 0 then n else {n with active := {n.active with term := .dated [⟨atDay mat,50⟩]}}
  Cession.execute a (Cession.admission a) (Cession.book a) g change

def bill (ground opens mat who msg cap part pre law special limit consent mode : Nat) : Record :=
  let a := billInput opens who msg cap part pre law special limit consent mode
  match runBill a ground mat with
  | .ok p => recordBill a p
  | .error _ => []

def tally (complied : Bool) (granted previous u : Nat) : Record :=
  let count := bit (u != 0)
  [bit complied,granted,u,100-previous-granted,granted-u,50-u,100-previous-u,count,2*count]

namespace P171
/- 4.4/1 · 219:23 · Obligations.Audit.BookPointClaims.outsider
Договор supply, долг price. 10 должен 20 цену 100. После cash-1 в день 3 доля уступается 30 в день 6. Долг advance/refund лица 20 перед 10 равен 50. Письмо в день 10. Заявление 10 лицу 30 в день 20 · Кто вправе сообщить об уступке цены
Сарбаш, отправитель прежний или новый кредитор. Проверка времени по основному прочтению.
Письмо подписано, указывает именно price и сделку cession, посторонний не уполномочен. Доля 60, оплата 10, предел 40, долг до востребования возникает вместе с основанием.
Поля фактов · who:отправитель;ground:день основания;msg:вручено
Поля ведомости · met:условия соблюдены;passed:перешло;used:зачёт;retained:цедент;balanceNew:цессионарий;activeLeft:встречный долг;fullLeft:вся цена;entries:операций;legs:записей
Одновременное основание проходит при письме 40, не проходит при письме 20 или 30. При основании дня 9 отправитель суммы не меняет.
Текст не решает вопрос о представительстве в данном опыте. В пилоте дополнительно проверено удаление фильтра прямо в Notice.state. -/
def docketKey : String := "Договор supply, долг price. 10 должен 20 цену 100. После cash-1 в день 3 доля уступается 30 в день 6. Долг advance/refund лица 20 перед 10 равен 50. Письмо в день 10. Заявление 10 лицу 30 в день 20 · Кто вправе сообщить об уступке цены"

def inputs : List Input :=
  [hearing docketKey [40,10,1] 20 20 0,
   hearing docketKey [20,10,1] 20 20 0,
   hearing docketKey [30,10,1] 20 20 0,
   hearing docketKey [20,9,1] 20 20 0,
   hearing docketKey [40,9,1] 20 20 0,
   hearing docketKey [20,10,0] 20 20 0,
   hearing docketKey [40,11,1] 20 20 0,
   hearing docketKey [30,11,1] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let who := ev.history.2.getD 0 0
  let ground := ev.history.2.getD 1 0
  let msg := ev.history.2.getD 2 0
  one (bill ground ground 0 who msg 40 60 10 0 0 0 0 0)

def separate (ev : Input) : Outcomes :=
  let who := ev.history.2.getD 0 0
  let ground := ev.history.2.getD 1 0
  let msg := ev.history.2.getD 2 0
  let closes := (who == 20 || who == 30) && msg == 1
  one (tally true 60 10 (if closes && ground ≥ 10 then 0 else 40))

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [_,passed,used,retained,balanceNew,activeLeft,fullLeft,entries,legs] =>
    10 + retained + balanceNew + used == 100 && activeLeft + used == 50 &&
      balanceNew + used == passed && fullLeft == retained + balanceNew &&
      entries == bit (used > 0) && entries ≤ 1 && legs == 2*entries
  | _ => false

def trial : Trial := ⟨docketKey,inputs,9,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,60,40,30,20,10,50,1,2]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,40,30,20,10,50,1,2]],[[1,60,40,30,20,10,50,1,2]],[[1,60,40,30,20,10,50,1,2]],[[1,60,40,30,20,10,50,1,2]],[[1,60,0,30,60,50,90,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P171

namespace P177
/- 4.7/1 · 224:29 · Obligations.Audit.BookPointClaims.requirements
Договор supply, долг price. 10 должен 20 цену 100. После cash-1 в день 3 доля уступается 30 в день 6. Долг advance/refund лица 20 перед 10 равен 50. Письмо в день 10. Заявление 10 лицу 30 в день 20 · Оценка соблюдения условий и переход права на цену
Сарбаш об ограничениях уступки. Последствие отсутствия специального согласия выбрано в реконструкции.
Доля 60, ранее уплачено 10, основание и долг до востребования в день 9, предел 40. Введён отдельный режим неперехода при отсутствии обязательного согласия.
Поля фактов · law:запрет закона;special:нужно согласие;limit:запрет договора;approval:согласие
Поля ведомости · met:условия соблюдены;passed:перешло;used:зачёт;retained:цедент;balanceNew:цессионарий;activeLeft:встречный долг;fullLeft:вся цена;entries:операций;legs:записей
Нарушение денежного запрета оставляет переход и зачёт. Прямой запрет и отсутствие специального согласия меняют также титул.
Нарушение не задаёт суммы убытка. Пилот отдельно исключает это же условие из Admission.Review.approvalsAndCovenantsMet. -/
def docketKey : String := "Договор supply, долг price. 10 должен 20 цену 100. После cash-1 в день 3 доля уступается 30 в день 6. Долг advance/refund лица 20 перед 10 равен 50. Письмо в день 10. Заявление 10 лицу 30 в день 20 · Оценка соблюдения условий и переход права на цену"

def inputs : List Input :=
  [hearing docketKey [0,0,1,0] 20 20 0,
   hearing docketKey [0,0,0,0] 20 20 0,
   hearing docketKey [0,0,1,1] 20 20 0,
   hearing docketKey [1,0,0,0] 20 20 0,
   hearing docketKey [0,1,0,0] 20 20 0,
   hearing docketKey [0,1,0,1] 20 20 0,
   hearing docketKey [1,0,1,0] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let law := ev.history.2.getD 0 0
  let special := ev.history.2.getD 1 0
  let limit := ev.history.2.getD 2 0
  let approval := ev.history.2.getD 3 0
  one (bill 9 9 0 20 1 40 60 10 law special limit approval 0)

def separate (ev : Input) : Outcomes :=
  let law := ev.history.2.getD 0 0
  let special := ev.history.2.getD 1 0
  let limit := ev.history.2.getD 2 0
  let approval := ev.history.2.getD 3 0
  let pass := law == 0 && (special == 0 || approval == 1)
  let kept := pass && (limit == 0 || approval == 1)
  one (tally kept (if pass then 60 else 0) 10 (if pass then 40 else 0))

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [_,passed,used,retained,balanceNew,activeLeft,fullLeft,entries,legs] =>
    10 + retained + balanceNew + used == 100 && activeLeft + used == 50 &&
      balanceNew + used == passed && fullLeft == retained + balanceNew &&
      entries == bit (used > 0) && entries ≤ 1 && legs == 2*entries
  | _ => false

def trial : Trial := ⟨docketKey,inputs,9,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,60,40,30,20,10,50,1,2]],[[1,60,40,30,20,10,50,1,2]],[[1,60,40,30,20,10,50,1,2]],[[0,0,0,90,0,50,90,0,0]],[[0,0,0,90,0,50,90,0,0]],[[1,60,40,30,20,10,50,1,2]],[[0,0,0,90,0,50,90,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P177

namespace P257
/- 6.4/§ · 316:29 · Obligations.Audit.BookOffset.maximal
Договор supply, долг price. 10 должен 20 цену 100. После cash-1 в день 3 доля уступается 30 в день 6. Долг advance/refund лица 20 перед 10 равен 50. Письмо в день 10. Заявление 10 лицу 30 в день 20 · Совпадающие денежные части двух требований
Сарбаш о прекращении в совпадающей части. Численный максимум при пределе заявления формализован в проекте.
Срок до востребования, основание и долг в день 9, письмо 20 получено. Используется участок цены сразу после платежа.
Поля фактов · cap:предел;part:доля;pre:платёж
Поля ведомости · met:условия соблюдены;passed:перешло;used:зачёт;retained:цедент;balanceNew:цессионарий;activeLeft:встречный долг;fullLeft:вся цена;entries:операций;legs:записей
Действует наименьший из трёх пределов. Доплата до уступки меняет остаток цедента при неизменной переданной части.
Учитывается одно заявление. Одна операция уменьшает два требования, экономическая сумма не удваивается. В пилоте изменён сам Stage.postWithOrder. -/
def docketKey : String := "Договор supply, долг price. 10 должен 20 цену 100. После cash-1 в день 3 доля уступается 30 в день 6. Долг advance/refund лица 20 перед 10 равен 50. Письмо в день 10. Заявление 10 лицу 30 в день 20 · Совпадающие денежные части двух требований"

def inputs : List Input :=
  [hearing docketKey [40,60,10] 20 20 0,
   hearing docketKey [0,60,10] 20 20 0,
   hearing docketKey [80,60,10] 20 20 0,
   hearing docketKey [40,25,10] 20 20 0,
   hearing docketKey [40,60,15] 20 20 0,
   hearing docketKey [1,60,10] 20 20 0,
   hearing docketKey [80,50,10] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let cap := ev.history.2.getD 0 0
  let part := ev.history.2.getD 1 0
  let pre := ev.history.2.getD 2 0
  one (bill 9 9 0 20 1 cap part pre 0 0 0 0 0)

def separate (ev : Input) : Outcomes :=
  let cap := ev.history.2.getD 0 0
  let part := ev.history.2.getD 1 0
  let pre := ev.history.2.getD 2 0
  let u := (BookOffset.posting 50 part cap).units
  one (tally true part pre u)

def balance (ev : Input) (sheet : Record) : Bool :=
  let cap := ev.history.2.getD 0 0
  let part := ev.history.2.getD 1 0
  let pre := ev.history.2.getD 2 0
  match sheet with
  | [_,passed,used,retained,balanceNew,activeLeft,fullLeft,entries,legs] =>
    pre + retained + balanceNew + used == 100 && activeLeft + used == 50 &&
      balanceNew + used == passed && fullLeft == retained + balanceNew &&
      entries == bit (used > 0) && entries ≤ 1 && legs == 2*entries && used ≤ cap && (used == cap || used == 50 || used == part)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,9,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,60,40,30,20,10,50,1,2]],[[1,60,0,30,60,50,90,0,0]],[[1,60,50,30,10,0,40,1,2]],[[1,25,25,65,0,25,65,1,2]],[[1,60,40,25,20,10,45,1,2]],[[1,60,1,30,59,49,89,1,2]],[[1,50,50,40,0,0,40,1,2]]] := by
  rw [trial.replay checked]
  rfl

theorem booked (ev : Input) (h : ev ∈ inputs) (u : Nat) :
    let cap := ev.history.2.getD 0 0
    let part := ev.history.2.getD 1 0
    let pre := ev.history.2.getD 2 0
    actual ev = one (tally true part pre u) ↔
      u ≤ 50 ∧ u ≤ part ∧ u ≤ cap ∧ (u = 50 ∨ u = part ∨ u = cap) := by
  have agreement : actual ev = separate ev := (trial.results checked ev h).2.2.1
  rw [agreement]
  dsimp only
  rw [← BookOffset.maximal]
  constructor
  · intro same
    exact (congrArg (fun rows : Outcomes => ((rows.getD 0 []).getD 2 0)) same).symm
  · intro e
    rw [e]
    rfl
end P257

namespace P259
/- 6.6/§ · 320:23 · Obligations.Audit.BookAssigned.boundaryCase
Договор supply, долг price. 10 должен 20 цену 100. После cash-1 в день 3 доля уступается 30 в день 6. Долг advance/refund лица 20 перед 10 равен 50. Письмо в день 10. Заявление 10 лицу 30 в день 20 · Три времени по одному встречному требованию
0 — строгое прочтение Сарбаша по с. 321. 1 — реконструкция формулы с. 322. 2 — поздняя практика в принятой модели.
Уступлено 60, уплачено 10, предел 40. Вручение в день 10 от цедента. Нулевой срок обозначает долг до востребования. Для указанного срока основание не позже возникновения долга, долг не позже срока. Номер события в дне равен 0.
Поля фактов · ground:основание;opens:возникновение долга;mat:срок;mode:трактовка
Поля ведомости · met:условия соблюдены;passed:перешло;used:зачёт;retained:цедент;balanceNew:цессионарий;activeLeft:встречный долг;fullLeft:вся цена;entries:операций;legs:записей
При основании 9 и требовании до востребования перенос возникновения долга с 10 на 11 исключает зачёт в первых двух режимах. Для срочного долга срок 10 уже поздний в обоих, для третьего допустим срок 20.
У автора нет отдельного казуса одновременности. Правило о дате возникновения самого долга в первых двух режимах — конкретизация прежней модели. Поздняя практика вынесена отдельно. -/
def docketKey : String := "Договор supply, долг price. 10 должен 20 цену 100. После cash-1 в день 3 доля уступается 30 в день 6. Долг advance/refund лица 20 перед 10 равен 50. Письмо в день 10. Заявление 10 лицу 30 в день 20 · Три времени по одному встречному требованию"

def inputs : List Input :=
  [hearing docketKey [9,9,0] 20 20 0,
   hearing docketKey [9,9,9] 20 20 0,
   hearing docketKey [9,9,10] 20 20 0,
   hearing docketKey [9,9,11] 20 20 0,
   hearing docketKey [9,9,13] 20 20 0,
   hearing docketKey [9,9,20] 20 20 0,
   hearing docketKey [9,9,21] 20 20 0,
   hearing docketKey [9,10,0] 20 20 0,
   hearing docketKey [9,10,10] 20 20 0,
   hearing docketKey [9,10,11] 20 20 0,
   hearing docketKey [9,10,13] 20 20 0,
   hearing docketKey [9,10,20] 20 20 0,
   hearing docketKey [9,10,21] 20 20 0,
   hearing docketKey [9,11,0] 20 20 0,
   hearing docketKey [9,11,11] 20 20 0,
   hearing docketKey [9,11,13] 20 20 0,
   hearing docketKey [9,11,20] 20 20 0,
   hearing docketKey [9,11,21] 20 20 0,
   hearing docketKey [10,10,0] 20 20 0,
   hearing docketKey [10,10,10] 20 20 0,
   hearing docketKey [10,10,11] 20 20 0,
   hearing docketKey [10,10,13] 20 20 0,
   hearing docketKey [10,10,20] 20 20 0,
   hearing docketKey [10,10,21] 20 20 0,
   hearing docketKey [10,11,0] 20 20 0,
   hearing docketKey [10,11,11] 20 20 0,
   hearing docketKey [10,11,13] 20 20 0,
   hearing docketKey [10,11,20] 20 20 0,
   hearing docketKey [10,11,21] 20 20 0,
   hearing docketKey [11,11,0] 20 20 0,
   hearing docketKey [11,11,11] 20 20 0,
   hearing docketKey [11,11,13] 20 20 0,
   hearing docketKey [11,11,20] 20 20 0,
   hearing docketKey [11,11,21] 20 20 0,
   hearing docketKey [9,9,0] 20 20 1,
   hearing docketKey [9,9,9] 20 20 1,
   hearing docketKey [9,9,10] 20 20 1,
   hearing docketKey [9,9,11] 20 20 1,
   hearing docketKey [9,9,13] 20 20 1,
   hearing docketKey [9,9,20] 20 20 1,
   hearing docketKey [9,9,21] 20 20 1,
   hearing docketKey [9,10,0] 20 20 1,
   hearing docketKey [9,10,10] 20 20 1,
   hearing docketKey [9,10,11] 20 20 1,
   hearing docketKey [9,10,13] 20 20 1,
   hearing docketKey [9,10,20] 20 20 1,
   hearing docketKey [9,10,21] 20 20 1,
   hearing docketKey [9,11,0] 20 20 1,
   hearing docketKey [9,11,11] 20 20 1,
   hearing docketKey [9,11,13] 20 20 1,
   hearing docketKey [9,11,20] 20 20 1,
   hearing docketKey [9,11,21] 20 20 1,
   hearing docketKey [10,10,0] 20 20 1,
   hearing docketKey [10,10,10] 20 20 1,
   hearing docketKey [10,10,11] 20 20 1,
   hearing docketKey [10,10,13] 20 20 1,
   hearing docketKey [10,10,20] 20 20 1,
   hearing docketKey [10,10,21] 20 20 1,
   hearing docketKey [10,11,0] 20 20 1,
   hearing docketKey [10,11,11] 20 20 1,
   hearing docketKey [10,11,13] 20 20 1,
   hearing docketKey [10,11,20] 20 20 1,
   hearing docketKey [10,11,21] 20 20 1,
   hearing docketKey [11,11,0] 20 20 1,
   hearing docketKey [11,11,11] 20 20 1,
   hearing docketKey [11,11,13] 20 20 1,
   hearing docketKey [11,11,20] 20 20 1,
   hearing docketKey [11,11,21] 20 20 1,
   hearing docketKey [9,9,0] 20 20 2,
   hearing docketKey [9,9,9] 20 20 2,
   hearing docketKey [9,9,10] 20 20 2,
   hearing docketKey [9,9,11] 20 20 2,
   hearing docketKey [9,9,13] 20 20 2,
   hearing docketKey [9,9,20] 20 20 2,
   hearing docketKey [9,9,21] 20 20 2,
   hearing docketKey [9,10,0] 20 20 2,
   hearing docketKey [9,10,10] 20 20 2,
   hearing docketKey [9,10,11] 20 20 2,
   hearing docketKey [9,10,13] 20 20 2,
   hearing docketKey [9,10,20] 20 20 2,
   hearing docketKey [9,10,21] 20 20 2,
   hearing docketKey [9,11,0] 20 20 2,
   hearing docketKey [9,11,11] 20 20 2,
   hearing docketKey [9,11,13] 20 20 2,
   hearing docketKey [9,11,20] 20 20 2,
   hearing docketKey [9,11,21] 20 20 2,
   hearing docketKey [10,10,0] 20 20 2,
   hearing docketKey [10,10,10] 20 20 2,
   hearing docketKey [10,10,11] 20 20 2,
   hearing docketKey [10,10,13] 20 20 2,
   hearing docketKey [10,10,20] 20 20 2,
   hearing docketKey [10,10,21] 20 20 2,
   hearing docketKey [10,11,0] 20 20 2,
   hearing docketKey [10,11,11] 20 20 2,
   hearing docketKey [10,11,13] 20 20 2,
   hearing docketKey [10,11,20] 20 20 2,
   hearing docketKey [10,11,21] 20 20 2,
   hearing docketKey [11,11,0] 20 20 2,
   hearing docketKey [11,11,11] 20 20 2,
   hearing docketKey [11,11,13] 20 20 2,
   hearing docketKey [11,11,20] 20 20 2,
   hearing docketKey [11,11,21] 20 20 2]

def actual (ev : Input) : Outcomes :=
  let ground := ev.history.2.getD 0 0
  let opens := ev.history.2.getD 1 0
  let mat := ev.history.2.getD 2 0
  let mode := ev.reading
  one (bill ground opens mat 20 1 40 60 10 0 0 0 0 mode)

def separate (ev : Input) : Outcomes :=
  let ground := ev.history.2.getD 0 0
  let opens := ev.history.2.getD 1 0
  let mat := ev.history.2.getD 2 0
  let mode := ev.reading
  let groundOK := if mode == 0 then decide (ground < 10) else decide (ground ≤ 10)
  let claimOK := opens ≤ 10 || mode == 2
  let dueOK := mat == 0 || (if mode == 2 then decide (mat ≤ 20) else decide (mat < 10))
  one (tally true 60 10 (if groundOK && claimOK && dueOK then 40 else 0))

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [_,passed,used,retained,balanceNew,activeLeft,fullLeft,entries,legs] =>
    10 + retained + balanceNew + used == 100 && activeLeft + used == 50 &&
      balanceNew + used == passed && fullLeft == retained + balanceNew &&
      entries == bit (used > 0) && entries ≤ 1 && legs == 2*entries && (used == 0 || used == 40)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,9,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,60,40,30,20,10,50,1,2]],[[1,60,40,30,20,10,50,1,2]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,40,30,20,10,50,1,2]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,40,30,20,10,50,1,2]],[[1,60,40,30,20,10,50,1,2]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,40,30,20,10,50,1,2]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,40,30,20,10,50,1,2]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,40,30,20,10,50,1,2]],[[1,60,40,30,20,10,50,1,2]],[[1,60,40,30,20,10,50,1,2]],[[1,60,40,30,20,10,50,1,2]],[[1,60,40,30,20,10,50,1,2]],[[1,60,40,30,20,10,50,1,2]],[[1,60,0,30,60,50,90,0,0]],[[1,60,40,30,20,10,50,1,2]],[[1,60,40,30,20,10,50,1,2]],[[1,60,40,30,20,10,50,1,2]],[[1,60,40,30,20,10,50,1,2]],[[1,60,40,30,20,10,50,1,2]],[[1,60,0,30,60,50,90,0,0]],[[1,60,40,30,20,10,50,1,2]],[[1,60,40,30,20,10,50,1,2]],[[1,60,40,30,20,10,50,1,2]],[[1,60,40,30,20,10,50,1,2]],[[1,60,0,30,60,50,90,0,0]],[[1,60,40,30,20,10,50,1,2]],[[1,60,40,30,20,10,50,1,2]],[[1,60,40,30,20,10,50,1,2]],[[1,60,40,30,20,10,50,1,2]],[[1,60,40,30,20,10,50,1,2]],[[1,60,0,30,60,50,90,0,0]],[[1,60,40,30,20,10,50,1,2]],[[1,60,40,30,20,10,50,1,2]],[[1,60,40,30,20,10,50,1,2]],[[1,60,40,30,20,10,50,1,2]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]],[[1,60,0,30,60,50,90,0,0]]] := by
  rw [trial.replay checked]
  rfl

theorem chronology :
    runBill (billInput 9 20 1 40 60 10 0 0 0 0 0) 10 13 = .error (.setoff (.history .chronology)) := by rfl

theorem selected_scale (a : Cession.Input) (h : Cession.Admissible a) :
    Cession.activeAmount a .sarbash2016 (some (Cession.day a.history.arisen)) = .ok 0 ∧
    Cession.activeAmount a .inclusive322 (some (Cession.day a.history.arisen)) = .ok a.history.counter :=
  ⟨Cession.coincident a h _,Cession.coincident a h _⟩
end P259

end Obligations.Audit.Trial272.Transfer
