import Audit.Trial272.Kernel
import Audit.BookRevisionAgreement
import Audit.BookRevisionHistory
import Audit.BookRevokeEffect
import Audit.BookRevokeForm

namespace Obligations.Audit.Trial272.Revisions
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open IndependentGuarantee IndependentGuarantee.Variation
def medium (n : Nat) : Medium := match n with
  | 0 => .oral
  | 1 => .paper
  | _ => .electronic
def classify (d : Decision) := match d with
  | .noPower => 0
  | .wrongForm => 1
  | .awaitingBeneficiary => 2
  | .accepted => 3
  | _ => 9

namespace P127
/- 3.15/1 · 178:37 · Obligations.Audit.BookRevoke.missing
Гарантия «г», банк, фонд, наследник. Банк сообщил об изменении в день 13, фонд дал согласие в 14, принципал в 15, везде во второй момент дня. До изменения лимит 400. Носитель 0 устно, 1 бумага, 2 электронный · Полномочие банка на отзыв перед фондом
Сарбаш. Содержание полномочия предшествует проверке формы.
Оговорка 0 отсутствует, 1 разрешает отзыв, 2 только изменение суммы. Нового соглашения сторон нет. Срез сразу после сообщения.
Поля фактов · power:оговорка;via:носитель
Поля ведомости · reason:0 нет права 1 форма 3 принят;remains:продолжает действовать;cap:предел
Без полномочия на отзыв банк остаётся связан на 400 при всех трёх носителях. Разрешение изменить сумму не заменяет отзыв.
Согласованный сторонами отзыв вне зарезервированного полномочия рассматривается отдельно. -/
def docketKey : String := "Гарантия «г», банк, фонд, наследник. Банк сообщил об изменении в день 13, фонд дал согласие в 14, принципал в 15, везде во второй момент дня. До изменения лимит 400. Носитель 0 устно, 1 бумага, 2 электронный · Полномочие банка на отзыв перед фондом"

def inputs : List Input :=
  [hearing docketKey [1,1] 13 13 0,
   hearing docketKey [0,1] 13 13 0,
   hearing docketKey [2,1] 13 13 0,
   hearing docketKey [0,0] 13 13 0,
   hearing docketKey [0,2] 13 13 0,
   hearing docketKey [1,0] 13 13 0,
   hearing docketKey [1,2] 13 13 0]

def actual (ev : Input) : Outcomes :=
  let power := ev.history.2.getD 0 0
  let via := ev.history.2.getD 1 0
  let clauses : List (ReservedPower String) := if power==0 then [] else [{scope := if power==1 then .revoke else .changeAmount}]
  let file := BookRevision.dossier clauses .revoke (medium via) false
  match file.stateAt ⟨13,2⟩ with
  | .ok s =>
    let g := s.external ⟨13,2⟩
    one [classify ((s.decisions.head?.map Prod.snd).getD .ended),bit g.isSome,((g.bind fun x => x.quantity.eval (fun _ _ => none) 13).getD 0)]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let power := ev.history.2.getD 0 0
  let via := ev.history.2.getD 1 0
  let ok := bit (power==1 && via>0)
  one [if power==1 then 1+2*ok else 0,1-ok,400*(1-ok)]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [reason,remains,cap] =>
    cap==400*remains && remains==bit (reason<3)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[3,0,0]],[[0,1,400]],[[0,1,400]],[[0,1,400]],[[0,1,400]],[[1,1,400]],[[3,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P127

namespace P128
/- 3.15/2 · 179:20 · Obligations.Audit.BookRevoke.form
Гарантия «г», банк, фонд, наследник. Банк сообщил об изменении в день 13, фонд дал согласие в 14, принципал в 15, везде во второй момент дня. До изменения лимит 400. Носитель 0 устно, 1 бумага, 2 электронный · Форма зарезервированного отзыва
Сарбаш, специальная оговорка меняет применимую форму. Механизм канала является реконструкцией.
Право на отзыв дано. Оговорка 0 исходная, 1 письменная, 2 устная, 3 только электронный реестр. У сообщений нет идентификатора канала. Условие о согласии фонда проверяется отдельно.
Поля фактов · clause:форма;via:носитель;needs:нужно согласие
Поля ведомости · decision:1 форма 2 ожидание 3 принят;live:гарантия действует
Меняется конкретное решение о сообщении. При ожидании согласия и при ненадлежащем канале гарантия пока действует по разным основаниям.
Организация и подлинность реестра не проверяются, исследуется только отсутствие согласованной метки. -/
def docketKey : String := "Гарантия «г», банк, фонд, наследник. Банк сообщил об изменении в день 13, фонд дал согласие в 14, принципал в 15, везде во второй момент дня. До изменения лимит 400. Носитель 0 устно, 1 бумага, 2 электронный · Форма зарезервированного отзыва"

def inputs : List Input :=
  [hearing docketKey [0,1,0] 13 13 0,
   hearing docketKey [0,0,0] 13 13 0,
   hearing docketKey [0,2,0] 13 13 0,
   hearing docketKey [1,2,0] 13 13 0,
   hearing docketKey [1,0,0] 13 13 0,
   hearing docketKey [2,0,0] 13 13 0,
   hearing docketKey [2,1,0] 13 13 0,
   hearing docketKey [3,2,0] 13 13 0,
   hearing docketKey [0,1,1] 13 13 0,
   hearing docketKey [2,0,1] 13 13 0,
   hearing docketKey [3,2,1] 13 13 0]

def actual (ev : Input) : Outcomes :=
  let clause := ev.history.2.getD 0 0
  let via := ev.history.2.getD 1 0
  let needs := ev.history.2.getD 2 0
  let f : BookRevoke.Form := match clause with | 0 => .original | 1 => .written | 2 => .oral | _ => .channel
  match (BookRevoke.file f (medium via) (on needs)).stateAt ⟨13,2⟩ with
  | .ok s => one [classify ((s.decisions.head?.map Prod.snd).getD .ended),bit (s.external ⟨13,2⟩).isSome]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let clause := ev.history.2.getD 0 0
  let via := ev.history.2.getD 1 0
  let needs := ev.history.2.getD 2 0
  let valid := (clause≤1 && via>0) || (clause==2 && via==0)
  if valid then one [3-needs,needs] else one [1,1]

def balance (ev : Input) (sheet : Record) : Bool :=
  let needs := ev.history.2.getD 2 0
  match sheet with
  | [decision,live] =>
    live==bit (decision<3) && (decision !=2 || needs==1)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,2,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[3,0]],[[1,1]],[[3,0]],[[3,0]],[[1,1]],[[3,0]],[[1,1]],[[1,1]],[[2,1]],[[2,1]],[[1,1]]] := by
  rw [trial.replay checked]
  rfl
end P128

namespace P129
/- 3.15/3 · 179:41 · Obligations.Audit.BookRevoke.ordinary
Гарантия «г», банк, фонд, наследник. Банк сообщил об изменении в день 13, фонд дал согласие в 14, принципал в 15, везде во второй момент дня. До изменения лимит 400. Носитель 0 устно, 1 бумага, 2 электронный · Момент получения согласия фонда и действие отзыва
Сарбаш об оговорённом согласии бенефициара. Два отношения и порядок внутри дня детализированы программой.
Право на отзыв дано, форма исходная, для устной передачи нет разрешения. Отдельно сравниваем момент до и после фактического получения, сведения известны к дню 15.
Поля фактов · via:носитель;needs:согласие фонда;cut:день;slot:момент
Поля ведомости · externalLive:внешнее действие;internalLive:во внутреннем отношении;limit:фонд защищён в пределах
При условии о согласии внешняя защита сохраняется до второго момента дня 14. Внутренние условия изменяются со второго момента дня 15.
При разных моментах внешняя и внутренняя суммы относятся к разным парам сторон, логического конфликта здесь нет. -/
def docketKey : String := "Гарантия «г», банк, фонд, наследник. Банк сообщил об изменении в день 13, фонд дал согласие в 14, принципал в 15, везде во второй момент дня. До изменения лимит 400. Носитель 0 устно, 1 бумага, 2 электронный · Момент получения согласия фонда и действие отзыва"

def inputs : List Input :=
  [hearing docketKey [1,1,2] 14 15 0,
   hearing docketKey [1,1,1] 14 15 0,
   hearing docketKey [1,1,2] 13 15 0,
   hearing docketKey [1,0,2] 13 15 0,
   hearing docketKey [1,1,2] 15 15 0,
   hearing docketKey [1,1,1] 15 15 0,
   hearing docketKey [0,1,2] 15 15 0,
   hearing docketKey [2,1,2] 14 15 0]

def actual (ev : Input) : Outcomes :=
  let via := ev.history.2.getD 0 0
  let needs := ev.history.2.getD 1 0
  let slot := ev.history.2.getD 2 0
  let cut := ev.cut.day
  match BookRevoke.live .original (medium via) (on needs) ⟨cut,slot⟩ ⟨15,2⟩ with
  | .ok (x,y) => one [bit x,bit y,400*bit x]
  | .error _ => []

def separate (ev : Input) : Outcomes :=
  let via := ev.history.2.getD 0 0
  let needs := ev.history.2.getD 1 0
  let slot := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let d := 2*cut+slot
  let x := bit (via==0 || d<28+2*needs)
  one [x,bit (via==0 || d<32),400*x]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [externalLive,internalLive,limit] =>
    externalLive≤internalLive && limit==400*externalLive
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,1,0]],[[1,1,400]],[[1,1,400]],[[0,1,0]],[[0,0,0]],[[0,1,0]],[[1,1,400]],[[0,1,0]]] := by
  rw [trial.replay checked]
  rfl
end P129

namespace P130
/- 3.15/4 · 180:16 · Obligations.Audit.BookRevision.agreed
Гарантия «г», банк, фонд, наследник. Банк сообщил об изменении в день 13, фонд дал согласие в 14, принципал в 15, везде во второй момент дня. До изменения лимит 400. Носитель 0 устно, 1 бумага, 2 электронный · Лимит 600 и согласие принципала на увеличение
Реконструкция применения согласия к затронутому полю и ранним платежам. Автор не даёт алгоритма свёртки.
Банк повысил предел 400 до 600, фонд одобрил в 14. Признак обратного охвата фиксирует текст согласия принципала. Для сравнения берём платёжную базу 500.
Поля фактов · retro:охват прежнего;cut:день условий;seen:день знания;tick:момент знания
Поля ведомости · outside:внешний лимит;inside:внутренний лимит;uncovered:разница для 500
После согласия фонда 600 и 400 могут сосуществовать. Только полученное согласие с обратным охватом сближает пределы за день 14. Без него они сходятся в 15.
Разница на базе 500 не устанавливает долг по регрессу. Фактического платежа банка этот пример не предполагает. -/
def docketKey : String := "Гарантия «г», банк, фонд, наследник. Банк сообщил об изменении в день 13, фонд дал согласие в 14, принципал в 15, везде во второй момент дня. До изменения лимит 400. Носитель 0 устно, 1 бумага, 2 электронный · Лимит 600 и согласие принципала на увеличение"

def inputs : List Input :=
  [hearing docketKey [1,2] 14 15 0,
   hearing docketKey [0,2] 14 15 0,
   hearing docketKey [1,1] 14 15 0,
   hearing docketKey [1,2] 14 14 0,
   hearing docketKey [0,2] 15 15 0,
   hearing docketKey [1,2] 13 15 0,
   hearing docketKey [0,2] 13 15 0]

def actual (ev : Input) : Outcomes :=
  let retro := ev.history.2.getD 0 0
  let tick := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let seen := ev.knownThrough.day
  match BookRevision.snapshot false (on retro) ⟨cut,2⟩ ⟨seen,tick⟩ with
  | .ok (some (.fixed a),some (.fixed b)) => one [a,b,min a 500-min b 500]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let retro := ev.history.2.getD 0 0
  let tick := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let seen := ev.knownThrough.day
  let change := bit (cut≥14)
  let agreed := change*bit (seen==15 && tick==2 && (on retro || cut≥15))
  one [400+200*change,400+200*agreed,100*(change-agreed)]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [outside,inside,uncovered] =>
    inside≤outside && uncovered+min inside 500==min outside 500
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[600,600,0]],[[600,400,100]],[[600,400,100]],[[600,400,100]],[[600,600,0]],[[400,400,0]],[[400,400,0]]] := by
  rw [trial.replay checked]
  rfl
end P130

end Obligations.Audit.Trial272.Revisions
