import Audit.Trial272.Kernel
import Audit.BookPauseCutsNotice
import Audit.BookPauseRoute

namespace Obligations.Audit.Trial272.Suspension
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open IndependentGuarantee IndependentGuarantee.GuaranteeResponse
def evidence (n : Nat) := if n==2 then none else some (on n)
def routeCode (a : GuaranteeResponse.Route Nat Nat) := match a with
  | .ordinary .noBalance => 0
  | .ordinary _ => 1
  | .suspended .. => 2
  | .refuse .. => 3
  | .unresolvedHold .. => 4
  | .payAfterHold _ => 5
  | _ => 9

namespace P140
/- 3.21/1 · 188:31 · Obligations.Audit.BookPause.refusal
Гарантия 100 банка 2 принципалу 1 в пользу 3, валюта 7. Вызов 17 на 20 при лимите 17. Событие 11, приложение 8. Комплект отправлен в день 30, завершён у банка в день 32. Обычная проверка до дня 37 · Отказ банка при пропуске срока или ненадлежащем акте
Сарбаш, самостоятельное основание отказа имеет приоритет перед обсуждением паузы.
Основное письмо в момент 4, приложение в 5. Конечный день 30. Приостановление заявлено в 33.2. Остаток по надлежащему требованию отдельно читается из отчёта проверки.
Поля фактов · closing:закрытие;actDoc:акт 8;hold:пауза
Поля ведомости · route:1 обычный 2 пауза 3 отказ;expiry:просрочено;missing:не тот акт;due:остаток
При запоздалом или лишённом акта пакете отказ сохраняется даже в период паузы. При надлежащем пакете остаётся требование на 17.
Пауза по подозрению и установленное основание отказа различаются. Разобрана одна причина за раз. -/
def docketKey : String := "Гарантия 100 банка 2 принципалу 1 в пользу 3, валюта 7. Вызов 17 на 20 при лимите 17. Событие 11, приложение 8. Комплект отправлен в день 30, завершён у банка в день 32. Обычная проверка до дня 37 · Отказ банка при пропуске срока или ненадлежащем акте"

def inputs : List Input :=
  [hearing docketKey [4,1,1] 33 33 0,
   hearing docketKey [5,1,1] 33 33 0,
   hearing docketKey [5,0,1] 33 33 0,
   hearing docketKey [5,1,0] 33 33 0,
   hearing docketKey [4,1,0] 33 33 0,
   hearing docketKey [5,0,0] 33 33 0]

def first (ev : Input) : Outcomes :=
  let closing := ev.history.2.getD 0 0
  let actDoc := ev.history.2.getD 1 0
  let hold := ev.history.2.getD 2 0
  let f := BookReviewCuts.file (some true) (on actDoc) .linked .dispatch (some closing) none
  let p := if on hold then BookPauseCuts.hold else {BookPauseCuts.hold with hold := none}
  match handle f p BookReviewCuts.now with
  | .ok (some z) =>
    let why := z.review.refusalReasons
    let amount := match z.review.outstanding with
      | some ⟨2,3,.perform ⟨.money 7,n⟩⟩ => n
      | none => 0
      | _ => 99
    one [routeCode (disposition {z.review with refusalReasons := []} z.suspension),bit (why.contains .expired),bit (why.contains (.nonconforming (.missing 8))),amount]
  | _ => []

def second (ev : Input) : Outcomes :=
  let closing := ev.history.2.getD 0 0
  let actDoc := ev.history.2.getD 1 0
  let hold := ev.history.2.getD 2 0
  let f := BookReviewCuts.file (some true) (on actDoc) .linked .dispatch (some closing) none
  let p := if on hold then BookPauseCuts.hold else {BookPauseCuts.hold with hold := none}
  match handle f p BookReviewCuts.now with
  | .ok (some z) =>
    let why := z.review.refusalReasons
    let amount := match z.review.outstanding with
      | some ⟨2,3,.perform ⟨.money 7,n⟩⟩ => n
      | none => 0
      | _ => 99
    one [routeCode (disposition {z.review with refusalReasons := [], outstanding := z.review.outstanding} z.suspension),bit (why.contains .expired),bit (why.contains (.nonconforming (.missing 8))),amount]
  | _ => []

theorem sameUpdate {Key Party : Type} (r : Examination.Report Key Party) :
    ({r with refusalReasons := []} : Examination.Report Key Party) =
    {r with refusalReasons := [],outstanding := r.outstanding} := by rfl

theorem sameCalculation (ev : Input) : first ev = second ev := by rfl

theorem allSix : inputs.map first = [[[0,1,0,0]],[[2,0,0,17]],[[0,0,1,0]],[[1,0,0,17]],[[0,1,0,0]],[[0,0,1,0]]] := by rfl

theorem observedDiscrepancy : inputs.map first ≠ [[[0,1,0,0]],[[2,0,0,0]],[[0,0,1,0]],[[1,0,0,0]],[[0,1,0,0]],[[0,0,1,0]]] := by
  rw [allSix]
  decide
#print axioms sameUpdate
#print axioms sameCalculation
#print axioms allSix
#print axioms observedDiscrepancy
end P140
end Obligations.Audit.Trial272.Suspension
