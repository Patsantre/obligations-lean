import Audit.Trial272.Kernel
import Audit.BookBeneficiaryTests

namespace Obligations.Audit.Trial272.LossCurve
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open BookBeneficiary

namespace P139
/- 3.20/§ · 187:19 · Obligations.Audit.BookBeneficiary.check_iff
Единая история возмещений по выплате 130
Сарбаш о последствиях необоснованного вызова. Кривая переноса фиксированной потери 60 — реконструкция, без предположения о порядке её покрытия.
К моменту возмещения 40 принципал принял на себя 30 потери. Второе наблюдение меняется. Рассчитываем допустимую часть убытка у принципала и остаток у банка при контрольном накопленном возмещении.
Поля фактов · paidAgain:накоплено во второй точке;lossAgain:перенесено во второй точке;probe:оценить при возмещении
Поля ведомости · coherent:согласовано;startLoss:минимум на принципале;endLoss:максимум на принципале;bankMin:минимум у банка;bankMax:максимум у банка
В точке 50 при записях 40→30 и 60→40 возможны доли от 30 до 40. Записи 40→30 и 50→45 несовместимы, поскольку перенос вырос на 15 при платеже 10.
Нулевые поля при конфликте наблюдений не означают отсутствие убытка. Отдельная совместимость каждой из двух записей не даёт общей кривой. -/
def docketKey : String := "Единая история возмещений по выплате 130"

def inputs : List Input :=
  [hearing docketKey [60,40,50] 20 20 0,
   hearing docketKey [50,40,50] 20 20 0,
   hearing docketKey [50,45,50] 20 20 0,
   hearing docketKey [60,30,50] 20 20 0,
   hearing docketKey [60,29,50] 20 20 0,
   hearing docketKey [60,40,40] 20 20 0,
   hearing docketKey [60,40,60] 20 20 0,
   hearing docketKey [60,45,50] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let paidAgain := ev.history.2.getD 0 0
  let lossAgain := ev.history.2.getD 1 0
  let probe := ev.history.2.getD 2 0
  let xs := anchors 130 60 [⟨40,30⟩,⟨paidAgain,lossAgain⟩]
  if check xs then
    let x := lower xs probe
    let y := upper xs probe 60
    one [1,x,y,60-y,60-x]
  else one [0,0,0,0,0]

def separate (ev : Input) : Outcomes :=
  let paidAgain := ev.history.2.getD 0 0
  let lossAgain := ev.history.2.getD 1 0
  let probe := ev.history.2.getD 2 0
  if lossAgain<30 || lossAgain-30>paidAgain-40 then one [0,0,0,0,0]
  else
    let inc := lossAgain-30
    let slack := paidAgain-40-inc
    let lo := 30+(probe-40-slack)
    let hi := 30+min inc (probe-40)
    one [1,lo,hi,60-hi,60-lo]

def balance (ev : Input) (sheet : Record) : Bool :=
  let probe := ev.history.2.getD 2 0
  match sheet with
  | [coherent,startLoss,endLoss,bankMin,bankMax] =>
    coherent==0 || (startLoss≤endLoss && startLoss+bankMax==60 && endLoss+bankMin==60 && endLoss≤probe)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,30,40,20,30]],[[1,40,40,20,20]],[[0,0,0,0,0]],[[1,30,30,30,30]],[[0,0,0,0,0]],[[1,30,30,30,30]],[[1,40,40,20,20]],[[1,35,40,20,25]]] := by
  rw [trial.replay checked]
  rfl

theorem conflictOfRecords :
    ¬ ∃ f, consistent 130 60 [⟨40,30⟩,⟨50,45⟩] f := by
  rintro ⟨f,h⟩
  have u := ((possible 130 60 _ 50 (f 50) (by decide)).mp ⟨f,h,rfl⟩).1
  have k := (check_iff _).mpr u
  exact Bool.false_ne_true k
theorem attainable (v : Nat) :
    (∃ f, consistent 130 60 [⟨40,30⟩,⟨60,40⟩] f ∧ f 50 = v) ↔ 30 ≤ v ∧ v ≤ 40 := by
  rw [possible 130 60 _ 50 v (by decide)]
  exact and_iff_right ((check_iff _).mp rfl)
end P139

end Obligations.Audit.Trial272.LossCurve
